import HeatResolvent
import ResolventCubic
import Mathlib.Tactic

/-! Assembly of the graph cubic bound and the scalar analytic certificate.
The hypothesis hLink explicitly identifies the normalized scalar resolvent
with the true graph matrix inverse. It is not yet discharged from joint
spectral support by this file. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphCubicFromScalarCertificate (hconn : G.Connected) (u v : V) (huv : u≠v)
    (s : Finset ℕ) (c : ℕ → ℝ) (hN : 5≤(Fintype.card V:ℝ))
    (J : ℕ) (hJ : 5≤J) (hJl : 3*Real.log (Fintype.card V:ℝ)≤(J:ℝ))
    (h0 : 0 ∈ s) (hc0 : c 0=1) (hMass : ∑ j ∈ s, |c j| ≤ (Fintype.card V:ℝ))
    (hHeat : ∀ t≥0,0≤spectralHeat s c t)
    (γ : ℝ) (hγ : 0<γ)
    (hLink : let T := 1+2*Real.log (J:ℝ); let σ := γ/T
      normalizedResolventSum s c T = (Fintype.card V:ℝ)*σ*((shiftedLaplacian G σ)⁻¹ v u)) :
    γ*(G.dist u v:ℝ)^3 ≤ 28*Real.exp 2*(1+2*Real.log (J:ℝ))*(Fintype.card V:ℝ) := by
  let N : ℝ := Fintype.card V
  let T := 1+2*Real.log (J:ℝ)
  let σ := γ/T
  have hj : (5:ℝ) ≤ J := by exact_mod_cast hJ
  have hT : 0<T := by dsimp [T]; linarith [Real.log_nonneg (by linarith : (1:ℝ)≤J)]
  have hσ : 0<σ := div_pos hγ hT
  have hN0 : 0<N := by dsimp [N]; linarith
  let d : ℝ := G.dist u v
  let R := (shiftedLaplacian G σ)⁻¹ v u
  have hlow := scalarResolventLower s c N hN J hJ hJl h0 hc0 hMass hHeat
  change Real.exp (-2)/7 ≤ normalizedResolventSum s c T at hlow
  change normalizedResolventSum s c T = N*σ*R at hLink
  rw [hLink] at hlow
  have hup := graphResolventCubic G σ hσ hconn u v huv
  change σ^2*R*d^3≤4 at hup
  have hleft := mul_le_mul_of_nonneg_right hlow (show 0≤σ*d^3 from by dsimp [d]; positivity)
  have hright := mul_le_mul_of_nonneg_left hup hN0.le
  have h := hleft.trans (show N*σ*R*(σ*d^3)≤4*N from by linarith)
  have hexp := Real.exp_pos 2
  rw [Real.exp_neg] at h
  have hh := mul_le_mul_of_nonneg_right h (show 0≤7*Real.exp 2*T from by positivity)
  calc
    γ*d^3 = (Real.exp 2)⁻¹/7*(σ*d^3)*(7*Real.exp 2*T) := by dsimp [σ]; field_simp [hexp.ne',hT.ne'] <;> ring
    _ ≤ (4*N)*(7*Real.exp 2*T) := hh
    _ = 28*Real.exp 2*T*N := by ring
#print axioms graphCubicFromScalarCertificate
end
end PeakDotReview
