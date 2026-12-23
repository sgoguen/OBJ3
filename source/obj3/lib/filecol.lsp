;; OBJ3 version 2
;; Copyright (c) 2000, Joseph Kiniry, Joseph Goguen, Sula Ma
;; Copyright (c) 1988,1991,1993 SRI International
;; All Rights Reserved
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

;; $Id: filecol.lsp,v 206.1 2003/09/26 13:02:36 kiniry Exp $

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;
; filecol -- output column position
; DANGER -- this is implementation dependent
; This used to get nice output line lengths; see replacement below
;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A default version.
(defun filecol (x) 0)

#+GCL
(Clines "extern int file_column(object);"
        "object obj3_filecol(object x) { return make_fixnum(file_column(x)); }")

#+GCL
(defentry obj3-file-column (object) (object obj3_filecol))

;; *standard-output* is a synonym for *terminal-io*, a two-way stream;
;; file_column only knows about the underlying file stream.
#+GCL
(defun filecol (x)
  (loop
    (cond ((si::synonym-stream-p x) (setq x (symbol-value (synonym-stream-symbol x))))
          ((typep x 'two-way-stream) (setq x (two-way-stream-output-stream x)))
          (t (return))))
  (let ((col (obj3-file-column x)))
    (if (and (integerp col) (<= 0 col)) col 0)))

#+SBCL
(defun filecol (x) (or (sb-impl::charpos x) 0))

#+LUCID
(defun filecol (x) (lucid::calculate-output-column x))

;; Need CMU and CLISP versions.

#| CMU version used to be:
(defun filecol (x)
  (let ((val (xp::output-position x)))
  (if val val
    0)))
|#

(defun file-column (strm)
  (if (eq 'stream (type-of strm))
    (filecol strm)
    0))

