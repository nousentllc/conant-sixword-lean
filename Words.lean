module
public import Infinite
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace Six
noncomputable section
theorem compose (A B : Mat) (x : I → K) : act A (act B x) = act (mul A B) x := by
  funext i
  unfold act
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, mul, dot_sum, Int.cast_sum, Int.cast_mul]

def digit (r e : Bool) : Mat :=
  if r then (if e then rowStep1 else rowStep0) else (if e then colStep1 else colStep0)

def twice (r e : Bool) : Mat :=
  if r then (if e then rowStep1p2 else rowStep0p2) else (if e then colStep1p2 else colStep0p2)
def thrice (r e : Bool) : Mat :=
  if r then (if e then rowStep1p3 else rowStep0p3) else (if e then colStep1p3 else colStep0p3)

theorem pair (r e : Bool) : mul (digit r e) (digit r e) = twice r e := by
  funext i j
  cases r <;> cases e
  · exact colStep0p2Check i j
  · exact colStep1p2Check i j
  · exact rowStep0p2Check i j
  · exact rowStep1p2Check i j

theorem triple (r e : Bool) : mul (digit r e) (twice r e) = thrice r e := by
  funext i j
  cases r <;> cases e
  · exact colStep0p3Check i j
  · exact colStep1p3Check i j
  · exact rowStep0p3Check i j
  · exact rowStep1p3Check i j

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

def prefixMat (r e : Bool) (n : ℕ) : Mat :=
  match n with
  | 1 => digit r e
  | 2 => twice r e
  | _ => thrice r e

def word (r : Bool) (x : I → K) (i : I) : K :=
  let e := first i
  let a := act (digit r e)
  let z := if count i = 1 then a x else if count i = 2 then a (a x) else a (a (a x))
  act (digit r (!e)) z (slot i)

theorem evalWord (r : Bool) (x : I → K) (i : I) :
    word r x i = act (mul (digit r (!first i))
      (prefixMat r (first i) (count i))) x (slot i) := by
  unfold word prefixMat
  dsimp only
  generalize count i = n
  match n with
  | 0 | 1 | 2 | _+3 => simp [compose, pair, triple]

theorem rows (r : Bool) (i k : I) :
    mul (digit r (!first i)) (prefixMat r (first i) (count i)) (slot i) k =
    2^(count i-1) * jet r i k := by
  cases r <;> fin_cases i
  · exact colWord0 k
  · exact colWord1 k
  · exact colWord2 k
  · exact colWord3 k
  · exact colWord4 k
  · exact colWord5 k
  · exact colWord6 k
  · exact colWord7 k
  · exact rowWord0 k
  · exact rowWord1 k
  · exact rowWord2 k
  · exact rowWord3 k
  · exact rowWord4 k
  · exact rowWord5 k
  · exact rowWord6 k
  · exact rowWord7 k

theorem readout (r : Bool) (x : I → K) (i : I) :
    word r x i = (2:K)^(count i-1) * act (jet r) x i := by
  rw [evalWord]
  simp only [act, rows, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum, mul_assoc]

-- Each integer step represents twice the quotient step.
def observed (r : Bool) (x : I → K) (i : I) := word r x i / (2:K)^(count i+1)

theorem identity (r : Bool) (x : I → K) (i : I) :
    act (jet r) x i = 4 * observed r x i := by
  have h : count i + 1 = count i - 1 + 2 := by fin_cases i <;> decide
  rw [observed, readout, h, pow_add, ← mul_div_assoc, eq_div_iff (by positivity)]
  rw [show (4:K) = 2^2 by norm_num]
  ac_rfl

theorem finiteLower (r : Bool) (x : I → K) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, ‖observed r x i‖ ≤ b) (j : I) :
    ‖x j‖ ≤ if j.val < 6 then 2*b else b/2 :=
  recover r x _ (identity r x) b hb h j
end
end Six

namespace Reach
open Six
theorem sixLower (row : Bool) (x : I → K) (s g l : ℕ → K)
    (M b : ℝ) (hb : 0 ≤ b) (hs : supB s M) (hs0 : ∀ i < 2, s i = 0)
    (seed : ∀ i : I, i.val < 6 → x i = s (i.val+2))
    (obs : ∀ i, ‖observed row x i‖ ≤ b)
    (hg : supB g (2 * max ‖x 6‖ ‖x 7‖))
    (hl : supB l (4 * max ‖x 6‖ ‖x 7‖))
    (out : supB (fun i => Q (action true (fun k => Q (action false s) k + g k)) i + l i) b)
    (sharp : ∀ D, supB s D → ‖x 6‖ ≤ D → ‖x 7‖ ≤ D → M ≤ D) : M ≤ 2*b :=
  lower row x _ s g l M b hb hs hs0 seed (Six.identity row x) obs hg hl out sharp
end Reach
