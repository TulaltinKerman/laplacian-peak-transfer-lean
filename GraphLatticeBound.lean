import GraphJointSupport
import Mathlib.Tactic

/-! The graph lattice-support lower bound, without a conditional heat or
resolvent identity. The only spectral assumption is integer spacing of
the nonzero grouped coefficients, i.e. the joint spectral support. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphLatticeHeat (u v : V) (γ : ℝ) (hγ : 0<γ)
    (hS : graphIntegerSupport G u v γ) (t : ℝ) (ht : 0≤t) :
    0 ≤ spectralHeat (graphIndexSet G u v γ) (graphNormalizedCoeff G u v γ) t := by
  unfold spectralHeat
  have h := graphNormalizedGrouping G u v γ hγ hS (fun r => Real.exp (-r*(t/γ)))
  have hh : (∑ j ∈ graphIndexSet G u v γ, graphNormalizedCoeff G u v γ j * Real.exp (-(j:ℝ)*t)) =
      (Fintype.card V:ℝ)*(∑ i : V, graphQ G v i*graphQ G u i*Real.exp (-(graphEigenvalue G i)*(t/γ))) := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    congr 2
    field_simp [hγ.ne']
  rw [hh]
  exact mul_nonneg (Nat.cast_nonneg _) (graphSpectralHeatNonnegative G (t/γ) (div_nonneg ht hγ.le) u v)

theorem graphLatticeResolventLink (u v : V) (γ T : ℝ) (hγ : 0<γ) (hT : 0<T)
    (hS : graphIntegerSupport G u v γ) :
    normalizedResolventSum (graphIndexSet G u v γ) (graphNormalizedCoeff G u v γ) T =
      (Fintype.card V:ℝ)*(γ/T)*((shiftedLaplacian G (γ/T))⁻¹ v u) := by
  let σ := γ/T
  have hσ : 0<σ := div_pos hγ hT
  have h := graphNormalizedGrouping G u v γ hγ hS (fun r => σ/(r+σ))
  unfold normalizedResolventSum
  change _ = (Fintype.card V:ℝ)*σ*((shiftedLaplacian G σ)⁻¹ v u)
  rw [graphResolventSpectralEntry G σ hσ, mul_assoc, Finset.mul_sum]
  calc
    _ = ∑ j ∈ graphIndexSet G u v γ, graphNormalizedCoeff G u v γ j*(σ/(γ*(j:ℝ)+σ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hpos : 0<γ*(j:ℝ)+σ := by positivity
      have hpos' : 0<1+(j:ℝ)*T := by positivity
      dsimp [σ] at hpos ⊢
      field_simp [hpos.ne', hpos'.ne', hT.ne', hγ.ne']
      <;> ring
    _ = _ := by
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem graphLatticeCubic (hconn : G.Connected) (u v : V) (huv : u≠v)
    (hN : 5≤(Fintype.card V:ℝ))
    (γ : ℝ) (hγ : 0<γ) (hS : graphIntegerSupport G u v γ)
    (J : ℕ) (hJ : 5≤J) (hJl : 3*Real.log (Fintype.card V:ℝ)≤(J:ℝ)) :
    γ*(G.dist u v:ℝ)^3 ≤ 28*Real.exp 2*(1+2*Real.log (J:ℝ))*(Fintype.card V:ℝ) := by
  have hj : (5:ℝ)≤J := by exact_mod_cast hJ
  have hT : 0<1+2*Real.log (J:ℝ) := by linarith [Real.log_nonneg (by linarith : (1:ℝ)≤J)]
  exact graphCubicFromScalarCertificate G hconn u v huv
    (graphIndexSet G u v γ) (graphNormalizedCoeff G u v γ) hN J hJ hJl
    (graphIndexZero G hconn u v γ) (graphNormalizedZero G hconn u v γ)
    (graphNormalizedMass G u v γ hγ hS) (graphLatticeHeat G u v γ hγ hS)
    γ hγ (graphLatticeResolventLink G u v γ _ hγ hT hS)

theorem ceilLogAtLeastFive (N : ℝ) (hN : 5≤N) : 5 ≤ ⌈3*Real.log N⌉₊ := by
  have hN0 : 0<N := by linarith
  have he : Real.exp (4/3:ℝ)<5 := by
    have hpow : (Real.exp 1)^4 < (5:ℝ)^3 := by
      calc
        _ < (2.7183:ℝ)^4 := by gcongr; linarith [Real.exp_one_lt_d9]
        _ < _ := by norm_num
    have heq : (Real.exp (4/3:ℝ))^3=(Real.exp 1)^4 := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
      norm_num
    by_contra! h
    have hp : (5:ℝ)^3≤(Real.exp (4/3:ℝ))^3 := by gcongr
    rw [heq] at hp
    linarith
  have hl : (4/3:ℝ)<Real.log N := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hN0]
    linarith
  have hc := Nat.le_ceil (3*Real.log N)
  by_contra! h
  have hcast : (⌈3*Real.log N⌉₊:ℝ)≤4 := by exact_mod_cast (show ⌈3*Real.log N⌉₊≤4 by omega)
  linarith

/-- Exact finite-size inequality, Theorem 2.3 (lattice-support part). -/
theorem graphLatticeCubicCeil (hconn : G.Connected) (u v : V) (huv : u≠v)
    (hN : 5≤(Fintype.card V:ℝ))
    (γ : ℝ) (hγ : 0<γ) (hS : graphIntegerSupport G u v γ) :
    γ*(G.dist u v:ℝ)^3 ≤
      28*Real.exp 2*(1+2*Real.log (⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ))*(Fintype.card V:ℝ) :=
  graphLatticeCubic G hconn u v huv hN γ hγ hS _ (ceilLogAtLeastFive _ hN) (Nat.le_ceil _)

#print axioms graphLatticeHeat
#print axioms graphLatticeResolventLink
#print axioms graphLatticeCubic
#print axioms ceilLogAtLeastFive
#print axioms graphLatticeCubicCeil
end
end PeakDotReview
