/-
  OBJ3 lexical analysis (`top/reader.lsp`).

  Tokens are separated by white space; the characters `( ) , [ ] { } _`
  are always tokens on their own.  We keep each token's line and source
  offsets so the top level can implement end-of-line comments and echo
  `***>` comments.
-/
namespace Obj3

structure Token where
  text : String
  line : Nat
  startPos : String.Pos
  stopPos : String.Pos
  deriving Inhabited, Repr

def isSingleChar (c : Char) : Bool :=
  c == '(' || c == ')' || c == ',' || c == '[' || c == ']' || c == '{' || c == '}' || c == '_'

def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

def tokenize (src : String) : Array Token := Id.run do
  let mut toks : Array Token := #[]
  let mut i : String.Pos := 0
  let mut line := 1
  let stop := src.endPos
  while i < stop do
    let c := src.get i
    if c == '\n' then
      line := line + 1
      i := src.next i
    else if isSpaceChar c then
      i := src.next i
    else if isSingleChar c then
      let j := src.next i
      toks := toks.push { text := c.toString, line, startPos := i, stopPos := j }
      i := j
    else
      let start := i
      let mut j := i
      while j < stop && !isSpaceChar (src.get j) && !isSingleChar (src.get j) do
        j := src.next j
      toks := toks.push { text := (src.extract start j), line, startPos := start, stopPos := j }
      i := j
  return toks

/-- Text from `p` to the end of its line (without the newline). -/
def restOfLine (src : String) (p : String.Pos) : String := Id.run do
  let mut j := p
  while j < src.endPos && src.get j != '\n' do
    j := src.next j
  return src.extract p j

end Obj3
