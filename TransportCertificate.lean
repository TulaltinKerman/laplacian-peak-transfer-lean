import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite weighted-current certificate for Lemma 2.1 (positive resolvent).
The theorem is a graph-flow lemma; it does not assume Laplacian peak transfer.
The graph-specific identification of the resolvent current and construction of
an admissible low-energy ramp are separate obligations. -/
open scoped BigOperators
namespace PeakDotReview
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Signed divergence on an oriented enumeration of edges. -/
def divergence (src dst : E → V) (J : E → ℝ) (x : V) : ℝ :=
  (∑ e : E, if src e = x then J e else 0) -
  (∑ e : E, if dst e = x then J e else 0)

/-- Discrete integration by parts; no graph regularity is required. -/
theorem summationByParts (src dst : E → V) (J : E → ℝ) (p : V → ℝ) :
    ∑ x : V, p x * divergence src dst J x =
      ∑ e : E, J e * (p (src e) - p (dst e)) := by
  classical
  unfold divergence
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1
  · rw [Finset.sum_comm]
    simp [eq_comm, mul_comm]
  · rw [Finset.sum_comm]
    simp [eq_comm, mul_comm]

/-- A source/sink of strength I produces the stated test-function pairing. -/
theorem sourceSinkPairing (src dst : E → V) (J : E → ℝ) (p : V → ℝ)
    (u v : V) (I : ℝ)
    (h : ∀ x : V, divergence src dst J x =
       (if x = u then I else 0) - (if x = v then I else 0)) :
    ∑ e : E, J e * (p (src e) - p (dst e)) = I * (p u - p v) := by
  rw [← summationByParts]
  simp_rw [h, mul_sub, Finset.sum_sub_distrib]
  simp [mul_comm]

/-- Energy for a potential with conductance w. -/
def potentialEnergy (src dst : E → V) (w : E → ℝ) (p : V → ℝ) : ℝ :=
  ∑ e : E, w e * (p (src e) - p (dst e))^2

omit [Fintype V] [DecidableEq V] in
/-- Quadratic Cauchy inequality for two potentials. -/
theorem weightedPotentialCauchy (src dst : E → V) (w : E → ℝ) (p q : V → ℝ)
    (hw : ∀ e : E, 0 ≤ w e) :
    (∑ e : E, w e * (p (src e)-p (dst e)) * (q (src e)-q (dst e)))^2 ≤
      potentialEnergy src dst w p * potentialEnergy src dst w q := by
  unfold potentialEnergy
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro e he
    exact mul_nonneg (hw e) (sq_nonneg _)
  · intro e he
    exact mul_nonneg (hw e) (sq_nonneg _)
  · intro e he
    ring_nf
    exact le_rfl

/-- Voltage-current identity and energy inequality if voltage stays in [0,1]. -/
theorem boundedCurrentEnergy (src dst : E → V) (w : E → ℝ) (p : V → ℝ)
    (u v : V) (I : ℝ) (hI : 0 ≤ I)
    (hc : ∀ x : V, divergence src dst (fun e => w e * (p (src e)-p (dst e))) x =
       (if x = u then I else 0) - (if x = v then I else 0))
    (hp : p u ≤ 1) (hp' : 0 ≤ p v) :
    potentialEnergy src dst w p ≤ I := by
  have he := sourceSinkPairing src dst (fun e => w e * (p (src e)-p (dst e))) p u v I hc
  have heq : potentialEnergy src dst w p = I*(p u-p v) := by
    unfold potentialEnergy
    rw [← he]
    apply Finset.sum_congr rfl
    intro e he'
    ring
  rw [heq]
  simpa using mul_le_mul_of_nonneg_left (show p u - p v ≤ 1 by linarith) hI

/-- Transport conclusion: given the network current and an admissible ramp
    whose energy is at most 4/d³, the current is at most 4/d³.
    All assumptions appear explicitly, independent of a resolvent. -/
theorem transportCubic (src dst : E → V) (w : E → ℝ) (p q : V → ℝ)
    (u v : V) (I d : ℝ) (hI : 0 < I) (hd : 0 < d)
    (hw : ∀ e : E, 0 ≤ w e)
    (hc : ∀ x : V, divergence src dst (fun e => w e * (p (src e)-p (dst e))) x =
       (if x = u then I else 0) - (if x = v then I else 0))
    (hp : p u ≤ 1) (hp' : 0 ≤ p v) (hq : q u = 1) (hq' : q v = 0)
    (hRamp : potentialEnergy src dst w q ≤ 4/d^3) : I*d^3 ≤ 4 := by
  have he := boundedCurrentEnergy src dst w p u v I hI.le hc hp hp'
  have hs := sourceSinkPairing src dst (fun e => w e * (p (src e)-p (dst e))) q u v I hc
  rw [hq,hq',sub_zero,mul_one] at hs
  have hcs := weightedPotentialCauchy src dst w p q hw
  rw [hs] at hcs
  have hnonneg : 0 ≤ potentialEnergy src dst w q := by
    unfold potentialEnergy
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (sq_nonneg _))
  have h1 : I^2 ≤ I*(4/d^3) :=
    hcs.trans ((mul_le_mul_of_nonneg_right he hnonneg).trans
      (mul_le_mul_of_nonneg_left hRamp hI.le))
  have hd3 : 0 < d^3 := by positivity
  have h2 : I ≤ 4/d^3 := by
    apply le_of_not_gt
    intro hbad
    have hmul := mul_lt_mul_of_pos_left hbad hI
    nlinarith
  exact (le_div_iff₀ hd3).mp h2

#print axioms summationByParts
#print axioms sourceSinkPairing
#print axioms weightedPotentialCauchy
#print axioms boundedCurrentEnergy
#print axioms transportCubic
end
end PeakDotReview
