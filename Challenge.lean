module
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
@[expose] public section
namespace Six
noncomputable section
abbrev I := Fin 8
abbrev Mat := I → I → Int
def vec (a b c d e f g h : Int) (i : I) : Int :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
def colStep0 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 10 2 0 0 0 0 0 6
  | 1 => vec (-8) 16 2 0 0 0 0 (-46)
  | 2 => vec 128 80 40 2 0 0 0 536
  | 3 => vec (-2048) 256 576 96 2 0 0 (-11184)
  | 4 => vec 65536 0 7168 3584 224 2 0 439552
  | 5 => vec (-4194304) 0 65536 131072 20480 512 0 (-33271808)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 (-1)
def colStep1 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 14 2 0 0 0 0 6 0
  | 1 => vec 16 24 2 0 0 0 (-26) 0
  | 2 => vec 192 208 56 2 0 0 216 0
  | 3 => vec (-2048) 1536 1216 128 2 0 (-3536) 0
  | 4 => vec 65536 8192 25600 6656 288 2 114944 0
  | 5 => vec (-4194304) 0 524288 360448 34816 640 (-7442432) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
def rowStep0 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 10 2 0 0 0 0 0 6
  | 1 => vec (-8) 16 2 0 0 0 0 (-48)
  | 2 => vec 128 80 40 2 0 0 0 576
  | 3 => vec (-2048) 256 576 96 2 0 0 (-12288)
  | 4 => vec 65536 0 7168 3584 224 2 0 491520
  | 5 => vec (-4194304) 0 65536 131072 20480 512 0 (-37748736)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 (-1)
def rowStep1 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 14 2 0 0 0 0 6 0
  | 1 => vec 16 24 2 0 0 0 (-24) 0
  | 2 => vec 192 208 56 2 0 0 192 0
  | 3 => vec (-2048) 1536 1216 128 2 0 (-3072) 0
  | 4 => vec 65536 8192 25600 6656 288 2 98304 0
  | 5 => vec (-4194304) 0 524288 360448 34816 640 (-6291456) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
abbrev K := ℚ_[2]
def act (A : Mat) (x : I → K) (i : I) : K := ∑ j, (A i j : K) * x j
def digit (r e : Bool) : Mat :=
  if r then (if e then rowStep1 else rowStep0) else (if e then colStep1 else colStep0)
def first (i : I) : Bool := decide (5 ≤ i.val)
def count (i : I) : ℕ :=
  match i.val with
  | 0 | 1 | 5 => 1
  | 2 | 6 => 2
  | _ => 3
def slot (i : I) : I :=
  match i.val with
  | 1 | 4 | 6 => 1
  | _ => 0
def word (r : Bool) (x : I → K) (i : I) : K :=
  let e := first i
  let a := act (digit r e)
  let z := if count i = 1 then a x else if count i = 2 then a (a x) else a (a (a x))
  act (digit r (!e)) z (slot i)
def observed (r : Bool) (x : I → K) (i : I) := word r x i / (2:K)^(count i+1)
end
end Six

namespace Six
theorem control (r : Bool) (x : I → K) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, ‖observed r x i‖ ≤ b) (j : I) :
    ‖x j‖ ≤ if j.val < 6 then 2*b else b/2 := by sorry
end Six

namespace Six
theorem attained (r : Bool) : ∃ x : I → K, ‖x 0‖ = 1 ∧ ∀ i, ‖observed r x i‖ ≤ 1/2 := by sorry
end Six
