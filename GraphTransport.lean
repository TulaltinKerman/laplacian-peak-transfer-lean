import TransportCertificate
import ResolventCurrent
import RampCertificate
import Mathlib.Tactic

/-! Assembly on the actual finite simple graph. Ordered pairs are enumerated
with half-conductances so every undirected edge is counted once. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def pairWeight (s : V → ℝ) (e : V × V) : ℝ :=
  if G.Adj e.1 e.2 then s e.1 * s e.2 / 2 else 0

def voltage (f g : V → ℝ) (x : V) : ℝ := f x / (f x + g x)

/-- Divergence when both orientations of every pair are used. -/
theorem pairDivergence (J : V × V → ℝ) (x : V) :
    divergence (E := V × V) Prod.fst Prod.snd J x =
      (∑ y : V, J (x,y)) - (∑ y : V, J (y,x)) := by
  classical
  unfold divergence
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_comm]
    simp
  · simp

omit [Fintype V] [DecidableEq V] in
/-- A pair-current defined using the half-conductance is half the determinant
    current on an adjacent pair. -/
theorem graphHalfCurrent (f g : V → ℝ) (h : ∀ x, 0 < f x+g x) (x y : V) :
    pairWeight G (fun z => f z+g z) (x,y)*(voltage f g x-voltage f g y) =
      if G.Adj x y then (f x*g y-g x*f y)/2 else 0 := by
  by_cases ha : G.Adj x y
  · simp only [pairWeight, voltage, ha, ite_true]
    have hdet := determinantVoltage (f x) (g x) (f y) (g y) (h x) (h y)
    linarith only [hdet, show (f x+g x)*(f y+g y)/2*(f x/(f x+g x)-f y/(f y+g y)) = ((f x+g x)*(f y+g y)*(f x/(f x+g x)-f y/(f y+g y)))/2 by ring]
  · simp [pairWeight, ha]

/-- Exact pointwise divergence of the voltage flow; the two half-oriented
currents produce exactly the single sum over neighbors. -/
theorem graphVoltageDivergence (f g : V → ℝ) (h : ∀ x, 0 < f x+g x) (x : V) :
    divergence (E := V × V) Prod.fst Prod.snd
      (fun e => pairWeight G (fun z => f z+g z) e *
        (voltage f g e.1-voltage f g e.2)) x =
    ∑ y ∈ G.neighborFinset x, (f x*g y-g x*f y) := by
  rw [pairDivergence]
  simp_rw [graphHalfCurrent G f g h]
  rw [← Finset.sum_sub_distrib, G.neighborFinset_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases ha : G.Adj x y
  · simp only [ha, ha.symm, ite_true]
    ring
  · have ha' : ¬ G.Adj y x := fun H => ha H.symm
    simp [ha,ha']

/-- Resolvent current bound on an actual connected graph, conditional only
    on a low-energy ramp for its layer geometry and scaled resolver equations. -/
theorem graphResolventRampBound (f g q : V → ℝ) (u v : V) (σ d : ℝ)
    (hσ : 0 < σ) (hd : 0 < d) (hconn : G.Connected)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0))
    (hg : ∀ x, (G.lapMatrix ℝ *ᵥ g) x + σ*g x = (if x=v then σ else 0))
    (hq : q u = 1) (hq' : q v = 0)
    (hRamp : potentialEnergy (E := V × V) Prod.fst Prod.snd
       (pairWeight G (fun z => f z+g z)) q ≤ 4/d^3) :
    (σ*f v)*d^3 ≤ 4 := by
  have hfpos := scaledResolventPositive G f u σ hσ hconn hf
  have hgpos := scaledResolventPositive G g v σ hσ hconn hg
  have hpos : ∀ x, 0 < f x+g x := fun x => add_pos (hfpos x) (hgpos x)
  apply transportCubic (E := V × V) Prod.fst Prod.snd
    (pairWeight G (fun z => f z+g z)) (voltage f g) q u v (σ*f v) d
    (mul_pos hσ (hfpos v)) hd ?_ ?_ ?_ ?_ hq hq' hRamp
  · intro e
    unfold pairWeight
    split_ifs
    · exact div_nonneg (mul_nonneg (hpos e.1).le (hpos e.2).le) (by norm_num)
    · exact le_rfl
  · intro x
    rw [graphVoltageDivergence G f g hpos]
    exact scaledResolventSourceSink G f g u v σ hf hg (scaledResolventReciprocity G f g u v σ hσ hf hg) x
  · exact (voltageInUnitInterval (f u) (g u) (hfpos u).le (hgpos u).le (hpos u)).2
  · exact (voltageInUnitInterval (f v) (g v) (hfpos v).le (hgpos v).le (hpos v)).1

#print axioms pairDivergence
#print axioms graphHalfCurrent
#print axioms graphVoltageDivergence
#print axioms graphResolventRampBound
end
end PeakDotReview
