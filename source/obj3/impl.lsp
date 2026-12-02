;; OBJ3 2.06,2.08,2.09 Copyright (c) 2000-2003 Joseph Kiniry, Joseph Goguen
;; OBJ3 2.05 Copyright (c) 2000 Sula Ma, Joseph Kiniry, Joseph Goguen
;; OBJ3 2.04 Copyright (c) 1988,1991,1993 SRI International
;; TRIM Copyright (c) 1994,2001 Lutz Hamel
;; All Rights Reserved.
;;
;; $Id: impl.lsp,v 206.2 2003/09/26 13:01:40 kiniry Exp $
;;
;; Maintainer:
;; Joseph Kiniry <kiniry@acm.org>

;;
;; Redistribution and use in source and binary forms, with or without
;; modification, are permitted provided that the following conditions are
;; met:
;; 
;;   o Redistributions of source code must retain the above copyright
;;   notice, this list of conditions and the following disclaimer.
;; 
;;   o Redistributions in binary form must reproduce the above copyright
;;   notice, this list of conditions and the following disclaimer in the
;;   documentation and/or other materials provided with the distribution.
;; 
;;   o Neither name of the Joseph Kiniry, Joseph Goguen, Sula Ma, or SRI
;;   International, nor the names of its contributors may be used to
;;   endorse or promote products derived from this software without
;;   specific prior written permission.
;; 
;; THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
;; ``AS IS'' AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
;; LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS
;; FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL SRI
;; INTERNATIONAL OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT,
;; INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
;; (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
;; SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
;; HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT,
;; STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
;; ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED
;; OF THE POSSIBILITY OF SUCH DAMAGE.

;;
;; $Id: impl.lsp,v 206.2 2003/09/26 13:01:40 kiniry Exp $
;;

; Implementation dependent code
; (This is loaded very early when compiling.)

#+LUCID (in-package :user)

#+LUCID
(eval-when (eval load compile)
  (pushnew "lsp" *load-source-pathname-types* :test #'equal)
  (pushnew :GENERIC *features*)
  (setq *print-pretty* t))

#+CMU
(eval-when (eval load compile)
  (setq *default-pathname-defaults* (make-pathname :type "lsp")))

#+CMU
(defun getenv-impl (x)
  (cdr (assoc x *environment-list*
	      :test #'(lambda (x y) (equal x (string y))))))

#+CMU
(defun bye ()
  (finish-output) (quit))

;;; SBCL
;;
;; OBJ3 lives in the USER package.  SBCL has no USER package, and its
;; COMMON-LISP-USER package uses SB-EXT etc., so OBJ3 gets its own
;; package with the nickname USER.  OBJ3 defines a structure named SORT,
;; which clashes with CL:SORT, so SORT is shadowed and the function is
;; forwarded to CL:SORT.

#+SBCL
(defpackage "OBJ3"
  (:use "COMMON-LISP")
  (:nicknames "USER")
  (:shadow "SORT"
           "UNION" "NUNION" "INTERSECTION" "NINTERSECTION"
           "SET-DIFFERENCE" "NSET-DIFFERENCE"))

#+SBCL (in-package "OBJ3")

#+SBCL
(defun sort (sequence predicate &rest args)
  (apply #'cl:sort sequence predicate args))

#+SBCL
(define-compiler-macro sort (&whole form sequence predicate &rest args)
  (declare (ignore form))
  `(cl:sort ,sequence ,predicate ,@args))


;; The order of the result of UNION etc. is implementation dependent.
;; OBJ3 prints some of these lists (e.g. "show all rules"), so use the
;; same order as GCL: the elements of LIST1, in order, then LIST2.
#+SBCL
(defun obj3-set-member (x list key test test-not)
  (let ((kx (if key (funcall key x) x)))
    (cond (test-not (member kx list :key key :test-not test-not))
          (test (member kx list :key key :test test))
          (t (member kx list :key key)))))

#+SBCL
(defun union (list1 list2 &key key test test-not)
  (append (remove-if #'(lambda (x) (obj3-set-member x list2 key test test-not))
                     list1)
          list2))

#+SBCL
(defun nunion (list1 list2 &rest args)
  (apply #'union list1 list2 args))

#+SBCL
(defun intersection (list1 list2 &key key test test-not)
  (remove-if-not #'(lambda (x) (obj3-set-member x list2 key test test-not))
                 list1))

#+SBCL
(defun nintersection (list1 list2 &rest args)
  (apply #'intersection list1 list2 args))

#+SBCL
(defun set-difference (list1 list2 &key key test test-not)
  (remove-if #'(lambda (x) (obj3-set-member x list2 key test test-not))
             list1))

#+SBCL
(defun nset-difference (list1 list2 &rest args)
  (apply #'set-difference list1 list2 args))

#+SBCL
(defun bye (&optional (code 0))
  (finish-output)
  (sb-ext:exit :code code :abort t))

#+SBCL
(defun quit (&optional (code 0)) (bye code))

#+SBCL
(defun system (cmd)
  (finish-output)
  (sb-ext:process-exit-code
   (sb-ext:run-program "/bin/sh" (list "-c" cmd)
                       :input t :output t :error t)))
