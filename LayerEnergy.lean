import GraphLayers
import Mathlib.Tactic

/-! The energy of a ramp is bounded by the layer cut masses. -/
open scoped BigOperators
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Discrete AM-GM summation over consecutive layer masses. -/
theorem adjacentMassSum (a : ℕ → ℝ) (d : ℕ) (ha : ∀ j, 0 ≤ a j) :
    ∑ i ∈ Finset.range d, Real.sqrt (a i*a (i+1)) ≤ ∑ i ∈ Finset.range (d+1), a i := by
  have hAM (i : ℕ) : Real.sqrt (a i*a (i+1)) ≤ (a i+a (i+1))/2 := by
    have h0 := Real.sqrt_nonneg (a i*a (i+1))
    have hsq := Real.sq_sqrt (mul_nonneg (ha i) (ha (i+1)))
    have hsum : 0 ≤ (a i+a (i+1))/2 := div_nonneg (add_nonneg (ha i) (ha (i+1))) (by norm_num)
    nlinarith [sq_nonneg (a i-a (i+1))]
  have h0 : ∑ i ∈ Finset.range d, a i ≤ ∑ i ∈ Finset.range (d+1), a i := by
    rw [Finset.sum_range_succ]
    linarith [ha d]
  have h1 : ∑ i ∈ Finset.range d, a (i+1) ≤ ∑ i ∈ Finset.range (d+1), a i := by
    rw [Finset.sum_range_succ']
    linarith [ha 0]
  calc
    _ ≤ ∑ i ∈ Finset.range d, (a i+a (i+1))/2 := Finset.sum_le_sum (fun i _ => hAM i)
    _ = ((∑ i ∈ Finset.range d, a i)+(∑ i ∈ Finset.range d, a (i+1)))/2 := by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- Oriented mass product between adjacent layers, before the half factor. -/
def forwardCut (ℓ : V → ℕ) (s : V → ℝ) (w : ℕ → ℝ) (x y : V) (i : ℕ) : ℝ :=
  if ℓ x=i ∧ ℓ y=i+1 then s x*s y*(w i)^2 else 0

omit [Fintype V] [DecidableEq V] in
theorem forwardCutNonnegative (ℓ : V → ℕ) (s : V → ℝ) (w : ℕ → ℝ)
    (hs : ∀ x, 0 ≤ s x) (x y : V) (i : ℕ) : 0 ≤ forwardCut ℓ s w x y i := by
  unfold forwardCut
  split_ifs
  · exact mul_nonneg (mul_nonneg (hs x) (hs y)) (sq_nonneg _)
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
/-- Each graph edge's weighted square difference is bounded by the sum over
    forward and backward complete adjacent-layer cuts, with factor 1/2. -/
theorem pairRampEdgeBound (ℓ : V → ℕ) (s : V → ℝ) (w : ℕ → ℝ) (d : ℕ)
    (hs : ∀ x, 0 ≤ s x) (hℓ : ∀ x, ℓ x ≤ d)
    (hstep : ∀ x y, G.Adj x y → ℓ x ≤ ℓ y+1 ∧ ℓ y ≤ ℓ x+1) (x y : V) :
    pairWeight G s (x,y)*(layerRamp ℓ w x-layerRamp ℓ w y)^2 ≤
      ((∑ i ∈ Finset.range d, forwardCut ℓ s w x y i)+
       (∑ i ∈ Finset.range d, forwardCut ℓ s w y x i))/2 := by
  classical
  have hsum0 (a b : V) : 0 ≤ ∑ i ∈ Finset.range d, forwardCut ℓ s w a b i :=
    Finset.sum_nonneg (fun i _ => forwardCutNonnegative ℓ s w hs a b i)
  by_cases ha : G.Adj x y
  · have hdiff := hstep x y ha
    by_cases he : ℓ x = ℓ y
    · rw [layerRampSame ℓ w he]
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact div_nonneg (add_nonneg (hsum0 x y) (hsum0 y x)) (by norm_num)
    · have hdif : ℓ y = ℓ x+1 ∨ ℓ x = ℓ y+1 := by omega
      rcases hdif with h|h
      · have hm : ℓ x ∈ Finset.range d := Finset.mem_range.mpr (by have := hℓ y; omega)
        have hb := Finset.single_le_sum (f := fun i => forwardCut ℓ s w x y i)
          (fun i _ => forwardCutNonnegative ℓ s w hs x y i) hm
        have hb' : s x*s y*(w (ℓ x))^2 ≤ ∑ i ∈ Finset.range d, forwardCut ℓ s w x y i := by
          simpa [forwardCut,h] using hb
        rw [layerRampNext ℓ w h]
        simp only [pairWeight,ha,ite_true]
        have hz : s x*s y/2*(w (ℓ x))^2 = s x*s y*(w (ℓ x))^2/2 := by ring
        rw [hz]
        linarith [hsum0 y x]
      · have hm : ℓ y ∈ Finset.range d := Finset.mem_range.mpr (by have := hℓ x; omega)
        have hb := Finset.single_le_sum (f := fun i => forwardCut ℓ s w y x i)
          (fun i _ => forwardCutNonnegative ℓ s w hs y x i) hm
        have hb' : s y*s x*(w (ℓ y))^2 ≤ ∑ i ∈ Finset.range d, forwardCut ℓ s w y x i := by
          simpa [forwardCut,h] using hb
        have hneg : layerRamp ℓ w x-layerRamp ℓ w y = -w (ℓ y) := by
          have ht := layerRampNext ℓ w h
          linarith
        rw [hneg]
        simp only [pairWeight,ha,ite_true,neg_sq]
        have hz : s x*s y/2*(w (ℓ y))^2 = s y*s x*(w (ℓ y))^2/2 := by ring
        rw [hz]
        linarith [hsum0 x y]
  · simp only [pairWeight,ha,ite_false,zero_mul]
    exact div_nonneg (add_nonneg (hsum0 x y) (hsum0 y x)) (by norm_num)

omit [DecidableEq V] in
/-- Expand complete cut mass by factoring the two vertex sums. -/
theorem forwardCutSum (ℓ : V → ℕ) (s : V → ℝ) (w : ℕ → ℝ) (i : ℕ) :
    ∑ x : V, ∑ y : V, forwardCut ℓ s w x y i =
      layerMass ℓ s i * layerMass ℓ s (i+1)*(w i)^2 := by
  classical
  have hxy (x y : V) : forwardCut ℓ s w x y i =
      (if ℓ x=i then s x else 0)*(if ℓ y=i+1 then s y else 0)*(w i)^2 := by
    by_cases hx : ℓ x=i <;> by_cases hy : ℓ y=i+1 <;> simp [forwardCut,hx,hy]
  simp_rw [hxy,← Finset.sum_mul,← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

/-- Complete graph-specific ramp energy inequality in terms of cut masses. -/
theorem graphRampEnergyBound (ℓ : V → ℕ) (s : V → ℝ) (w : ℕ → ℝ) (d : ℕ)
    (hs : ∀ x, 0 ≤ s x) (hℓ : ∀ x, ℓ x ≤ d)
    (hstep : ∀ x y, G.Adj x y → ℓ x ≤ ℓ y+1 ∧ ℓ y ≤ ℓ x+1) :
    potentialEnergy (E := V × V) Prod.fst Prod.snd (pairWeight G s) (layerRamp ℓ w) ≤
      ∑ i ∈ Finset.range d, layerMass ℓ s i * layerMass ℓ s (i+1)*(w i)^2 := by
  classical
  unfold potentialEnergy
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : V, ∑ y : V,
        ((∑ i ∈ Finset.range d, forwardCut ℓ s w x y i)+
         (∑ i ∈ Finset.range d, forwardCut ℓ s w y x i))/2 := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact pairRampEdgeBound G ℓ s w d hs hℓ hstep x y
    _ = _ := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y : V => ∑ i ∈ Finset.range d, forwardCut ℓ s w y x i)]
      rw [← two_mul]
      rw [show (2 : ℝ) * (∑ x : V, ∑ y : V, ∑ i ∈ Finset.range d, forwardCut ℓ s w x y i) / 2 = _ by ring]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range d)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      exact forwardCutSum ℓ s w i

#print axioms adjacentMassSum
#print axioms forwardCutNonnegative
#print axioms pairRampEdgeBound
#print axioms forwardCutSum
#print axioms graphRampEnergyBound
end
end PeakDotReview
