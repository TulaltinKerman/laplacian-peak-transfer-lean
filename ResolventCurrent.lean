import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

/-! Pointwise resolvent-current identities for the *actual* graph Laplacian.
This file proves the voltage representation and source/sink conservation for
solutions of the two resolvent equations; positivity and bounds are separate. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section

/-- The two-column determinant current is a weighted potential difference. -/
theorem determinantVoltage (fx gx fy gy : ℝ)
    (hx : 0 < fx+gx) (hy : 0 < fy+gy) :
    (fx+gx)*(fy+gy)*(fx/(fx+gx)-fy/(fy+gy)) = fx*gy-gx*fy := by
  field_simp [hx.ne',hy.ne']
  ring

/-- A positive pair gives a voltage between 0 and 1. -/
theorem voltageInUnitInterval (f g : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : 0 < f+g) : 0 ≤ f/(f+g) ∧ f/(f+g) ≤ 1 := by
  exact ⟨div_nonneg hf h.le, (div_le_one h).mpr (le_add_of_nonneg_right hg)⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The divergence of the determinant current is the commutator pairing of the
    two graph Laplacian equations. -/
theorem graphCurrentDivergence (f g : V → ℝ) (x : V) :
    (∑ y ∈ G.neighborFinset x, (f x*g y-g x*f y)) =
      g x*((G.lapMatrix ℝ *ᵥ f) x) - f x*((G.lapMatrix ℝ *ᵥ g) x) := by
  rw [G.lapMatrix_mulVec_apply',G.lapMatrix_mulVec_apply']
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- Source/sink conservation for scaled resolvents. This uses the unweighted
    `SimpleGraph.lapMatrix` itself, not an arbitrary matrix generator. -/
theorem scaledResolventSourceSink (f g : V → ℝ) (u v : V) (σ : ℝ)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0))
    (hg : ∀ x, (G.lapMatrix ℝ *ᵥ g) x + σ*g x = (if x=v then σ else 0))
    (hsym : g u = f v) (x : V) :
    ∑ y ∈ G.neighborFinset x, (f x*g y-g x*f y) =
      (if x=u then σ*f v else 0) - (if x=v then σ*f v else 0) := by
  rw [graphCurrentDivergence G]
  have hfx : (G.lapMatrix ℝ *ᵥ f) x = (if x=u then σ else 0)-σ*f x := by linarith [hf x]
  have hgx : (G.lapMatrix ℝ *ᵥ g) x = (if x=v then σ else 0)-σ*g x := by linarith [hg x]
  rw [hfx,hgx]
  by_cases hu : x=u <;> by_cases hv : x=v <;> simp_all <;> ring


/-- Unconditional discrete maximum principle for the scaled resolvent equation. -/
theorem scaledResolventNonnegative (f : V → ℝ) (u : V) (σ : ℝ) (hσ : 0 < σ)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0)) :
    ∀ x : V, 0 ≤ f x := by
  classical
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image Finset.univ f ⟨u,Finset.mem_univ u⟩
  intro x
  by_contra! hbad
  have hminneg := lt_of_le_of_lt (hmin x (Finset.mem_univ x)) hbad
  have hL : (G.lapMatrix ℝ *ᵥ f) z ≤ 0 := by
    rw [G.lapMatrix_mulVec_apply']
    apply Finset.sum_nonpos
    intro j hj
    exact sub_nonpos.mpr (hmin j (Finset.mem_univ j))
  have hσf : σ*f z < 0 := mul_neg_of_pos_of_neg hσ hminneg
  have hright : 0 ≤ if z=u then σ else 0 := by split_ifs <;> linarith
  linarith [hf z]

/-- Connectedness upgrades nonnegativity to strict positivity. -/
theorem scaledResolventPositive (f : V → ℝ) (u : V) (σ : ℝ) (hσ : 0 < σ)
    (hconn : G.Connected)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0)) :
    ∀ x : V, 0 < f x := by
  classical
  have hnon := scaledResolventNonnegative G f u σ hσ hf
  have hstep (x y : V) (ha : G.Adj x y) (hx : f x = 0) : f y = 0 := by
    have hEq := hf x
    rw [G.lapMatrix_mulVec_apply, hx, mul_zero, zero_sub, mul_zero, add_zero] at hEq
    have hsum0 : 0 ≤ (∑ t ∈ G.neighborFinset x, f t) := Finset.sum_nonneg (fun _ _ => hnon _)
    have hrhs : 0 ≤ if x=u then σ else 0 := by split_ifs <;> linarith
    have hsum : (∑ t ∈ G.neighborFinset x, f t) = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnon t)).mp hsum y ((G.mem_neighborFinset x y).mpr ha)
  have hu : 0 < f u := by
    by_contra! hbad
    have hzero : f u = 0 := le_antisymm hbad (hnon u)
    have hEq := hf u
    rw [G.lapMatrix_mulVec_apply, hzero, mul_zero, zero_sub, mul_zero, add_zero] at hEq
    simp at hEq
    have hsum0 : 0 ≤ (∑ t ∈ G.neighborFinset u, f t) := Finset.sum_nonneg (fun _ _ => hnon _)
    linarith
  intro x
  by_contra! hbad
  have hzero : f x = 0 := le_antisymm hbad (hnon x)
  have hr : Relation.ReflTransGen G.Adj x u := by
    rw [←G.reachable_eq_reflTransGen]
    exact hconn x u
  have hprop : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b → f a = 0 → f b = 0 := by
    intro a b hwalk
    induction hwalk with
    | refl => exact id
    | tail _ ha ih => exact fun h => hstep _ _ ha (ih h)
  have hfzero := hprop hr hzero
  linarith

/-- Summing a graph Laplacian applied to a vector gives zero. -/
theorem graphLaplacianSumZero (f : V → ℝ) :
    ∑ x : V, (G.lapMatrix ℝ *ᵥ f) x = 0 := by
  classical
  change (∑ x : V, ∑ y : V, G.lapMatrix ℝ x y * f y) = 0
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hcol (j : V) : ∑ i : V, G.lapMatrix ℝ i j = 0 := by
    have hrow := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) j
    change (∑ i : V, G.lapMatrix ℝ j i * 1) = 0 at hrow
    simp only [mul_one] at hrow
    rw [←hrow]
    apply Finset.sum_congr rfl
    intro i hi
    exact (G.isSymm_lapMatrix ℝ).apply j i
  simp_rw [hcol, zero_mul, Finset.sum_const_zero]

/-- The scaled solution has unit mass. -/
theorem scaledResolventMass (f : V → ℝ) (u : V) (σ : ℝ) (hσ : 0 < σ)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0)) :
    ∑ x : V, f x = 1 := by
  classical
  have hs : (∑ x : V, ((G.lapMatrix ℝ *ᵥ f) x + σ*f x)) =
      ∑ x : V, (if x=u then σ else 0) := Finset.sum_congr rfl (fun x _ => hf x)
  rw [Finset.sum_add_distrib, graphLaplacianSumZero G, ←Finset.mul_sum, zero_add] at hs
  simp at hs
  exact (mul_left_cancel₀ hσ.ne' (by simpa using hs))


/-- Real graph Laplacian is symmetric in its bilinear pairing. -/
theorem graphLaplacianPairSymm (f g : V → ℝ) :
    (∑ x : V, g x*((G.lapMatrix ℝ *ᵥ f) x)) =
    (∑ x : V, f x*((G.lapMatrix ℝ *ᵥ g) x)) := by
  classical
  change (∑ x : V, g x*(∑ y : V, G.lapMatrix ℝ x y * f y)) =
    (∑ x : V, f x*(∑ y : V, G.lapMatrix ℝ x y * g y))
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [(G.isSymm_lapMatrix ℝ).apply x y]
  ring

/-- Reciprocity of the two scaled resolvent solutions; no extra cospectrality. -/
theorem scaledResolventReciprocity (f g : V → ℝ) (u v : V) (σ : ℝ) (hσ : 0 < σ)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0))
    (hg : ∀ x, (G.lapMatrix ℝ *ᵥ g) x + σ*g x = (if x=v then σ else 0)) :
    g u = f v := by
  classical
  have h := graphLaplacianPairSymm G f g
  have hfx (x : V) : (G.lapMatrix ℝ *ᵥ f) x = (if x=u then σ else 0)-σ*f x := by linarith [hf x]
  have hgx (x : V) : (G.lapMatrix ℝ *ᵥ g) x = (if x=v then σ else 0)-σ*g x := by linarith [hg x]
  simp_rw [hfx,hgx,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero] at h
  simp at h
  have hsum : (∑ x : V, g x*(σ*f x)) = ∑ x : V, f x*(σ*g x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hsum] at h
  have he : g u*σ = f v*σ := by linarith
  exact mul_right_cancel₀ hσ.ne' he

#print axioms graphLaplacianPairSymm
#print axioms scaledResolventReciprocity
#print axioms scaledResolventNonnegative
#print axioms scaledResolventPositive
#print axioms graphLaplacianSumZero
#print axioms scaledResolventMass
#print axioms determinantVoltage
#print axioms voltageInUnitInterval
#print axioms graphCurrentDivergence
#print axioms scaledResolventSourceSink
end
end PeakDotReview
