import GraphLatticeBound
import Mathlib.Tactic

/-! State the finite bound in the same form as the paper, and eliminate
the implicit occurrence of n from its logarithmic denominator for γ=1. -/
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphDistCard (hconn : G.Connected) (u v : V) :
    G.dist u v < Fintype.card V := by
  obtain ⟨p,hp,he⟩ := hconn.exists_path_of_dist u v
  rw [← he]
  exact hp.length_lt

theorem graphLatticeSizeBound (hconn : G.Connected) (u v : V) (hd : 4≤G.dist u v)
    (γ : ℝ) (hγ : 0<γ) (hS : graphIntegerSupport G u v γ) :
    γ*(G.dist u v:ℝ)^3 /
      (28*Real.exp 2*(1+2*Real.log (⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ))) ≤ (Fintype.card V:ℝ) := by
  have hN : 5≤(Fintype.card V:ℝ) := by exact_mod_cast (show 5≤Fintype.card V by have := graphDistCard G hconn u v; omega)
  have huv : u≠v := by intro he; subst v; simp at hd
  have hJ : (5:ℝ)≤(⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ) := by exact_mod_cast ceilLogAtLeastFive _ hN
  have hT : 0<1+2*Real.log (⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ) := by
    linarith [Real.log_nonneg (by linarith : (1:ℝ)≤(⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ))]
  have hden : 0<28*Real.exp 2*(1+2*Real.log (⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ)) := by positivity
  apply (div_le_iff₀ hden).mpr
  have h := graphLatticeCubicCeil G hconn u v huv hN γ hγ hS
  linarith

theorem graphIntegralSupportExplicit (hconn : G.Connected) (u v : V)
    (hd : 4≤G.dist u v) (hS : graphIntegerSupport G u v 1) :
    (G.dist u v:ℝ)^3 /
      (28*Real.exp 2*(1+2*Real.log (1+9*Real.log (G.dist u v:ℝ)))) ≤ (Fintype.card V:ℝ) := by
  let d : ℝ := G.dist u v
  let n : ℝ := Fintype.card V
  have hd' : 4≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hn : 5≤n := by dsimp [n]; exact_mod_cast (show 5≤Fintype.card V by have := graphDistCard G hconn u v; omega)
  have hn0 : 0<n := by linarith
  let Q := 28*Real.exp 2*(1+2*Real.log (1+9*Real.log d))
  have hl : 0≤Real.log d := Real.log_nonneg (by linarith)
  have hl' : 0≤Real.log (1+9*Real.log d) := Real.log_nonneg (by linarith)
  have hQ : 1≤Q := by
    dsimp [Q]
    have he : 1≤Real.exp 2 := by norm_num
    nlinarith [mul_nonneg (show 0≤Real.exp 2 by positivity) hl']
  have hQ0 : 0<Q := by linarith
  change d^3/Q≤n
  by_cases h : d^3≤n
  · exact (div_le_self (by positivity) hQ).trans h
  · have hnD : n≤d^3 := le_of_not_ge h
    have hlog : Real.log n≤3*Real.log d := by
      have hlog' := Real.log_le_log hn0 hnD
      rw [Real.log_pow] at hlog'
      exact_mod_cast hlog'
    have hceil : (⌈3*Real.log n⌉₊ : ℝ) ≤ 1+9*Real.log d := by
      have hc := Nat.ceil_lt_add_one (show 0≤3*Real.log n by have := Real.log_nonneg (by linarith : (1:ℝ)≤n); positivity)
      linarith
    have hJ : (5:ℝ)≤(⌈3*Real.log n⌉₊:ℝ) := by exact_mod_cast ceilLogAtLeastFive _ hn
    have hlogJ := Real.log_le_log (by linarith : 0<(⌈3*Real.log n⌉₊:ℝ)) hceil
    have hQ' : 28*Real.exp 2*(1+2*Real.log (⌈3*Real.log n⌉₊:ℝ)) ≤ Q := by
      dsimp [Q]
      gcongr
    have hbound := graphLatticeSizeBound G hconn u v hd 1 (by norm_num) hS
    simp only [one_mul] at hbound
    change d^3/(28*Real.exp 2*(1+2*Real.log (⌈3*Real.log n⌉₊:ℝ))) ≤ n at hbound
    have hden : 0<28*Real.exp 2*(1+2*Real.log (⌈3*Real.log n⌉₊:ℝ)) := by
      have := Real.log_nonneg (by linarith : (1:ℝ)≤(⌈3*Real.log n⌉₊:ℝ))
      positivity
    exact (div_le_div_of_nonneg_left (by positivity : 0≤d^3) hden hQ').trans hbound

#print axioms graphDistCard
#print axioms graphLatticeSizeBound
#print axioms graphIntegralSupportExplicit
end
end PeakDotReview
