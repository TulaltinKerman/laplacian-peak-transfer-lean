import GraphEvolution
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! The vertex lower bound immediately yields a general edge bound.
This is not the stronger nearly quintic edge estimate in the full draft. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exactLaplacianPeakEdgeBound (hconn : G.Connected) (u v : V)
    (hd : 4≤G.dist u v) (t : ℝ) (ht : 0<t)
    (hpeak : ‖NormedSpace.exp (((t:ℂ)*Complex.I) • G.lapMatrix ℂ) v u‖ =
      ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v r|) :
    (G.dist u v:ℝ)^3 /
      (28*Real.exp 2*(1+2*Real.log (1+9*Real.log (G.dist u v:ℝ)))) ≤ (G.edgeFinset.card:ℝ)+1 := by
  have h := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at h
  exact (exactLaplacianPeakVertexBound G hconn u v hd t ht hpeak).trans (by exact_mod_cast h)
#print axioms exactLaplacianPeakEdgeBound
end
end PeakDotReview
