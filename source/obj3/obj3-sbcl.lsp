;; Build OBJ3 with SBCL.
;;
;;   cd source/obj3 && sbcl --non-interactive --load obj3-sbcl.lsp
;;
;; Compiles every OBJ3 source file to a fasl under sbcl-fasl/, loads
;; them, reads the standard prelude and saves an executable image to
;; ../../bin/obj3-sbcl.

(setq *print-case* :downcase)
;; GCL reads 1.5 as a long-float (= double); match it.
(setq *read-default-float-format* 'double-float)
(load "impl.lsp")
(in-package "OBJ3")

(defvar *obj3-fasl-dir* "sbcl-fasl/")

(defun obj3-compile-and-load (file)
  (let* ((src (concatenate 'string file ".lsp"))
         (fasl (concatenate 'string *obj3-fasl-dir* file ".fasl")))
    (ensure-directories-exist fasl)
    ;; Always recompile: the whole system builds in a few seconds and a
    ;; stale fasl (e.g. after a macro change) is a confusing failure.
    (format t "~&; compiling ~a~%" src)
    (finish-output)
    (handler-bind ((warning #'muffle-warning))
      (compile-file src :output-file (merge-pathnames fasl)))
    (load fasl)))

;; The OBJ3 sources predate ANSI style checks; keep the build quiet.
(declaim (sb-ext:muffle-conditions style-warning sb-ext:compiler-note))
(proclaim '(optimize (speed 1) (safety 1) (debug 1)))

(load "obj3-files.lsp")
(format t "Loading version: ~a~%" +version+)

;; GCL's build loads every source file before compiling any of them, so
;; the sources freely use special variables and macros ahead of their
;; definitions.  Mimic that (as the old CMU build did) by first
;; proclaiming every DEFVAR special and defining every macro.
(defun obj3-process-defs (file)
  (with-open-file (in (concatenate 'string file ".lsp"))
    (let ((eof '#:eof))
      (loop for form = (read in nil eof)
            until (eq form eof)
            when (consp form)
              do (case (car form)
                   ((defvar defparameter)
                    (proclaim `(special ,(cadr form))))
                   ((defmacro)
                    (eval form)))))))

(dolist (file *obj3_files*)
  (obj3-process-defs file))

(let ((*compile-verbose* nil) (*compile-print* nil)
      (*load-verbose* nil))
  (dolist (file *obj3_files*)
    (obj3-compile-and-load file)))

(defvar obj3-load-time (get-time-string))
(setq *obj3_files* nil)
(obj3-init)
(let (($$debug nil))
  (obj_input "prelude/obj3sp"))

;; GCL drops into its debugger on a Lisp error.  An SBCL image would
;; just die, so report the error and go back to the OBJ> prompt, the way
;; OBJ3's own errors do.  Set OBJ3_DEBUG to also get a backtrace.
(defun obj3-lisp-error (condition)
  (fresh-line)
  (format t "Lisp error: ~a~%" condition)
  (when (sb-ext:posix-getenv "OBJ3_DEBUG")
    (sb-debug:print-backtrace :count 40))
  (finish-output)
  (throw *top-level-tag* nil))

(defun obj3-top-level ()
  (setq *package* (find-package "OBJ3"))
  (setq *print-case* :downcase)
  (setq *read-default-float-format* 'double-float)
  (sig-setup)
  (timer)
  (let ((res (catch *top-level-tag*
               (handler-bind ((serious-condition #'obj3-lisp-error)
                              (sb-sys:interactive-interrupt #'obj3-lisp-error))
                 (obj3))
               'ok-exit)))
    (if (eq res 'ok-exit)
        (bye)
        (progn
          (format t "OBJ3 loading error~%")
          (terpri)
          (bye 1)))))

(ensure-directories-exist "../../bin/")
(unless (sb-ext:posix-getenv "OBJ3_NO_SAVE")
 (sb-ext:save-lisp-and-die "../../bin/obj3-sbcl"
                          :executable t
                          :toplevel #'obj3-top-level
                          :save-runtime-options nil))
