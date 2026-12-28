import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! An exact reciprocal-square ramp bound, the analytic-free heart of (2)
in the positive resolvent manuscript. Here xᵢ = √(Aᵢ Aᵢ₊₁); the graph-layer
mass estimate ∑ xᵢ ≤ M and edge-ramp realization remain separate. -/
open scoped BigOperators
namespace PeakDotReview
noncomputable section

/-- Two applications of finite Cauchy–Schwarz give the cubic inequality. -/
theorem reciprocalSquareCubic {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hs : s.Nonempty) :
    (s.card : ℝ)^3 ≤ (∑ i ∈ s, x i)^2 * (∑ i ∈ s, (x i)⁻¹^2) := by
  classical
  let A : ℝ := ∑ i ∈ s, x i
  let B : ℝ := ∑ i ∈ s, (x i)⁻¹
  let C : ℝ := ∑ i ∈ s, (x i)⁻¹^2
  let n : ℝ := s.card
  have hn : 0 < n := by
    change 0 < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i hi => (hx i hi).le)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => inv_nonneg.mpr (hx i hi).le)
  have h1 : n^2 ≤ A*B := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (f := fun i => x i) (g := fun i => (x i)⁻¹) (r := fun _ => (1:ℝ))
      (fun i hi => (hx i hi).le)
      (fun i hi => inv_nonneg.mpr (hx i hi).le)
      (fun i hi => by rw [mul_inv_cancel₀ (hx i hi).ne']; norm_num)
    simpa [A,B,n] using h
  have h2 : B^2 ≤ n*C := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => (x i)⁻¹)
    simpa [B,C,n] using h
  have h3 : (n^2)*(n^2) ≤ (A*B)*(A*B) :=
    mul_le_mul h1 h1 (sq_nonneg _) (mul_nonneg hA hB)
  have h4 : A^2*B^2 ≤ A^2*(n*C) := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
  have h5 : n^4 ≤ n*(A^2*C) := by
    calc
      n^4 = (n^2)*(n^2) := by ring
      _ ≤ (A*B)*(A*B) := h3
      _ = A^2*B^2 := by ring
      _ ≤ A^2*(n*C) := h4
      _ = n*(A^2*C) := by ring
  change n^3 ≤ A^2*C
  apply le_of_not_gt
  intro hbad
  have hbad' := mul_lt_mul_of_pos_left hbad hn
  nlinarith only [h5,hbad']

/-- The explicit normalized ramp increments have sum one. -/
theorem rampSumOne {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hs : s.Nonempty) :
    ∑ i ∈ s, ((x i)⁻¹^2)/(∑ j ∈ s, (x j)⁻¹^2) = 1 := by
  have hz : 0 < ∑ j ∈ s, (x j)⁻¹^2 := by
    exact Finset.sum_pos (fun j hj => pow_pos (inv_pos.mpr (hx j hj)) 2) hs
  rw [← Finset.sum_div, div_self hz.ne']

/-- The resulting energy is exactly the reciprocal of the inverse-square sum. -/
theorem rampEnergy {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hs : s.Nonempty) :
    ∑ i ∈ s, (x i)^2 * (((x i)⁻¹^2)/(∑ j ∈ s, (x j)⁻¹^2))^2 =
      1/(∑ j ∈ s, (x j)⁻¹^2) := by
  let Z : ℝ := ∑ j ∈ s, (x j)⁻¹^2
  have hz : 0 < Z := by
    exact Finset.sum_pos (fun j hj => pow_pos (inv_pos.mpr (hx j hj)) 2) hs
  change ∑ i ∈ s, (x i)^2 * (((x i)⁻¹^2)/Z)^2 = 1/Z
  calc
    _ = ∑ i ∈ s, ((x i)⁻¹^2)/Z^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [(hx i hi).ne', hz.ne']
    _ = Z/Z^2 := by rw [← Finset.sum_div]
    _ = 1/Z := by field_simp [hz.ne']

/-- In particular, if the layer mass sum is bounded by M, the ramp energy has
    the required d⁻³ cost. -/
theorem rampEnergyBound {ι : Type*} (s : Finset ι) (x : ι → ℝ) (M : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hs : s.Nonempty)
    (hM : ∑ i ∈ s, x i ≤ M) :
    (∑ i ∈ s, (x i)^2 * (((x i)⁻¹^2)/(∑ j ∈ s, (x j)⁻¹^2))^2) ≤ M^2/(s.card : ℝ)^3 := by
  rw [rampEnergy s x hx hs]
  have hn : 0 < (s.card : ℝ)^3 := pow_pos (by exact_mod_cast hs.card_pos) 3
  have hz : 0 < ∑ j ∈ s, (x j)⁻¹^2 :=
    Finset.sum_pos (fun j hj => pow_pos (inv_pos.mpr (hx j hj)) 2) hs
  have ha : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => (hx i hi).le)
  have hsquare : (∑ i ∈ s, x i)^2 ≤ M^2 := by nlinarith
  have hc := reciprocalSquareCubic s x hx hs
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hsquare hz.le)
  apply (div_le_div_iff₀ hz hn).mpr
  simpa [one_mul] using hc'

#print axioms reciprocalSquareCubic
#print axioms rampSumOne
#print axioms rampEnergy
#print axioms rampEnergyBound
end
end PeakDotReview
