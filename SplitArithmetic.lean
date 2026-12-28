import Std.Tactic

/-! Independent local algebra checks for the split slot proof, Theorem 6.1.
These are arithmetic identities only, not a formalization of graph existence. -/
namespace PeakDotReview

def ceilDiv (a k : Int) : Int := -(-a / k)
def correction (a k : Int) : Int := k * ceilDiv a k - a

/-- The surplus of ceiling division agrees with the Euclidean remainder of
    the negative numerator. -/
theorem correction_eq_emod (a k : Int) : correction a k = (-a) % k := by
  unfold correction ceilDiv
  rw [Int.mul_neg, Int.mul_comm k]
  have h := Int.ediv_mul_add_emod (-a) k
  omega

theorem correction_bounds (a k : Int) (hk : 0 < k) :
    0 ≤ correction a k ∧ correction a k < k := by
  rw [correction_eq_emod]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hk⟩

theorem correction_zero (k : Int) : correction 0 k = 0 := by
  rw [correction_eq_emod]
  simp

theorem correction_at_multiple (m k : Int) : correction (k*m) k = 0 := by
  rw [correction_eq_emod]
  apply Int.emod_eq_zero_of_dvd
  exact ⟨-m, by simp [Int.mul_neg]⟩

/-- Local column count identity: exact A-load after adjacent index exchanges. -/
theorem splitBalance (k m q0 q1 x : Int) :
    k * (q1 - q0) - (k * q1 - (x + 1) * m) + (k * q0 - x * m) = m := by
  rw [Int.mul_sub, Int.add_mul]
  simp only [Int.one_mul]
  omega

/-- Corrected loads for the actual ceiling-based assignment, not merely
    abstract integer variables. -/
theorem splitBalanceCeil (k m x : Int) :
    k * (ceilDiv ((x+1)*m) k - ceilDiv (x*m) k) -
      correction ((x+1)*m) k + correction (x*m) k = m := by
  unfold correction
  exact splitBalance k m _ _ x

/-- Each index has at least two A slots when the A pool is at least 2k. -/
theorem slotCount_ge_two (k m x : Int) (hk : 0 < k) (hm : 2*k ≤ m) :
    2 ≤ ceilDiv ((x+1)*m) k - ceilDiv (x*m) k := by
  let a := ceilDiv ((x+1)*m) k - ceilDiv (x*m) k
  have hb0 := correction_bounds (x*m) k hk
  have hb1 := correction_bounds ((x+1)*m) k hk
  have h := splitBalanceCeil k m x
  change k * a - correction ((x+1)*m) k + correction (x*m) k = m at h
  change 2 ≤ a
  by_cases ha : a ≤ 1
  · have hm' := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ k by omega)
    rw [Int.mul_one] at hm'
    omega
  · omega

/-- In the same assignment, every B index has at least two slots when
    the B pool has at least 2k slots. -/
theorem complementSlotCount_ge_two (k mA mB x q : Int)
    (hk : 0 < k) (hmB : 2*k ≤ mB) (hQ : k*q = mA+mB) :
    2 ≤ q - (ceilDiv ((x+1)*mA) k - ceilDiv (x*mA) k) := by
  let a := ceilDiv ((x+1)*mA) k - ceilDiv (x*mA) k
  let b := q - a
  have hA := splitBalanceCeil k mA x
  change k*a - correction ((x+1)*mA) k + correction (x*mA) k = mA at hA
  have hB : k*b + correction ((x+1)*mA) k - correction (x*mA) k = mB := by
    change k*(q-a) + correction ((x+1)*mA) k - correction (x*mA) k = mB
    rw [Int.mul_sub]
    omega
  have hb0 := correction_bounds (x*mA) k hk
  have hb1 := correction_bounds ((x+1)*mA) k hk
  change 2 ≤ b
  by_cases hb : b ≤ 1
  · have h := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ k by omega)
    rw [Int.mul_one] at h
    omega
  · omega

/-- At the terminal index x=k the correction is zero, as at x=0. -/
theorem correction_terminal (k m : Int) : correction (k*m) k = 0 :=
  correction_at_multiple m k

/-- Telescoping count identity for any sequence of cumulative counts. -/
def sumIncrements (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumIncrements f n + (f (n+1) - f n)

theorem sumIncrements_telescopes (f : Nat → Int) (n : Nat) :
    sumIncrements f n = f n - f 0 := by
  induction n with
  | zero => simp [sumIncrements]
  | succ n ih => simp only [sumIncrements, ih]; omega

/-- If all slots partition into A and B, correcting A fixes B as well. -/
theorem complementaryBalance (total a b mA mB : Int)
    (hTotal : total = mA + mB) (hPartition : a + b = total)
    (hA : a = mA) : b = mB := by omega

/-- The two doubled endpoint weights leave precisely one part in k².
A cancellation-free (denominator-cleared) identity. -/
theorem weightNumerator (k : Int) :
    k * (k - 1) + (k - 1) = k * k - 1 := by
  rw [Int.mul_sub]
  simp only [Int.mul_one]
  omega

/-- Total count of ordered incidences on a regular graph, if edge counting has
already been established (pure algebra). -/
theorem regularEdgeCount (n degree m : Nat) (h : n * degree = 2 * m) :
    n * degree / 2 = m := by omega

#print axioms correction_eq_emod
#print axioms correction_bounds
#print axioms correction_zero
#print axioms correction_at_multiple
#print axioms splitBalance
#print axioms splitBalanceCeil
#print axioms slotCount_ge_two
#print axioms complementSlotCount_ge_two
#print axioms correction_terminal
#print axioms sumIncrements_telescopes
#print axioms complementaryBalance
#print axioms weightNumerator
#print axioms regularEdgeCount
end PeakDotReview
