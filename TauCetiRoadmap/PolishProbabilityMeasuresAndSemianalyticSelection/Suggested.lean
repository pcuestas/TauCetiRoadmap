/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import TauCeti.MeasureTheory.Constructions.Polish.Analytic
public import TauCeti.MeasureTheory.Constructions.Polish.Capacitability
public import TauCeti.MeasureTheory.Constructions.Polish.Graph
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.MeasureTheory.MeasurableSpace.Projection
public import TauCeti.MeasureTheory.MeasurableSpace.Selection
public import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Polish probability measures, universal measurability, and semianalytic selection: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Finset Function Preorder Topology TopologicalSpace MeasurableSpace MeasureTheory
  ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal MeasureTheory ProbabilityTheory Topology
  unitInterval

universe u v w

namespace TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection

/-! ## Layer 0: Topological Lusin and Suslin spaces and analytic measurable spaces -/

section Layer0

/-! ### §0.1 Topological Lusin and Suslin spaces -/

/-- Topological Suslin space: Hausdorff with `AnalyticSet univ` (D&M A III.16, III.67). -/
class IsSuslinTopSpace (X : Type u) [TopologicalSpace X] : Prop where
  toT2Space : T2Space X
  analyticSet_univ : AnalyticSet (Set.univ : Set X)

/-- Topological Lusin space: Hausdorff with a finer Polish topology (D&M A III.16, III.67). -/
class IsLusinTopSpace (X : Type u) [τ : TopologicalSpace X] : Prop where
  toT2Space : T2Space X
  exists_polish_le : ∃ τ' : TopologicalSpace X, τ' ≤ τ ∧ @PolishSpace X τ'

attribute [instance 150] IsSuslinTopSpace.toT2Space
attribute [instance 100] IsLusinTopSpace.toT2Space

/-- `IsLusinTopSpace` instance for `PolishSpace`. -/
instance PolishSpace.instIsLusinTopSpace {X : Type u} [τ : TopologicalSpace X] [PolishSpace X] :
    IsLusinTopSpace X :=
  ⟨inferInstance, τ, le_rfl, inferInstance⟩

/-- `IsSuslinTopSpace` instance for `PolishSpace`. -/
instance (priority := 150) PolishSpace.instIsSuslinTopSpace {X : Type u}
    [TopologicalSpace X] [PolishSpace X] :
    IsSuslinTopSpace X :=
  ⟨inferInstance, by borelize X; exact MeasurableSet.univ.analyticSet⟩

/-- Every topological Lusin space is topological Suslin (D&M A III.67). -/
theorem isSuslinTopSpace_of_isLusinTopSpace (X : Type u)
    [TopologicalSpace X] [IsLusinTopSpace X] :
    IsSuslinTopSpace X := by
  sorry

/-- `IsSuslinTopSpace` instance for `IsLusinTopSpace`. -/
instance (priority := 100) IsLusinTopSpace.instIsSuslinTopSpace {X : Type u}
    [TopologicalSpace X] [IsLusinTopSpace X] :
    IsSuslinTopSpace X :=
  isSuslinTopSpace_of_isLusinTopSpace X

/-- Analyticity iff topological Suslin subspace in a Hausdorff space (D&M A III.16, III.67). -/
theorem isSuslinTopSpace_subtype_iff_analyticSet {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} :
    IsSuslinTopSpace A ↔ AnalyticSet A := by
  sorry

/-- Every topological Lusin Borel space is `StandardBorelSpace` (D&M A III.19–20, III.68; Bogachev
II Thm. 6.7.4). -/
theorem IsLusinTopSpace.standardBorelSpace (X : Type u)
    [TopologicalSpace X] [IsLusinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    StandardBorelSpace X := by
  sorry

/-- Compatible Lusin topology iff `StandardBorelSpace` (D&M A III.19–20, III.68). -/
theorem exists_isLusinTopSpace_borelSpace_iff_standardBorelSpace (X : Type u) [MeasurableSpace X] :
    (∃ _ : TopologicalSpace X, BorelSpace X ∧ IsLusinTopSpace X) ↔ StandardBorelSpace X := by
  refine ⟨fun ⟨τ, hB, hL⟩ ↦ @IsLusinTopSpace.standardBorelSpace X τ hL _ hB, fun h ↦ ?_⟩
  obtain ⟨τ, hB, hP⟩ := h.polish
  exact ⟨τ, hB, @PolishSpace.instIsLusinTopSpace X τ hP⟩

/-- Separability and hereditary Lindelöfness of topological Suslin spaces (D&M A III.63, III.67). -/
theorem IsSuslinTopSpace.separableSpace_and_hereditarilyLindelofSpace (X : Type u)
    [TopologicalSpace X] [IsSuslinTopSpace X] :
    SeparableSpace X ∧ HereditarilyLindelofSpace X := by
  sorry

/-- Product Borel identity `BorelSpace (X × Y)` for Suslin spaces (D&M A III.63, III.67). -/
theorem IsSuslinTopSpace.borelSpace_prod (X : Type u) (Y : Type v)
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace (X × Y) := by
  sorry

/-- Metrizability of compact subsets of topological Suslin spaces (D&M A III.66–67). -/
theorem IsSuslinTopSpace.metrizableSpace_of_isCompact {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] {K : Set X} (hK : IsCompact K) :
    MetrizableSpace K := by
  sorry

/-- Countable separation and compact inner regularity on Suslin Borel spaces (D&M A III.68–69). -/
theorem countablySeparated_and_innerRegular_of_isSuslinTopSpace (X : Type u)
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    CountablySeparated X ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ], μ.InnerRegularCompactLTTop := by
  sorry

/-- Continuous image permanence for `IsSuslinTopSpace` and `IsLusinTopSpace`. -/
theorem isSuslinTopSpace_and_isLusinTopSpace_image {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    (IsSuslinTopSpace X → Surjective f → IsSuslinTopSpace Y) ∧
      (IsLusinTopSpace X → Bijective f → IsLusinTopSpace Y) := by
  sorry

/-- Countable products preserve `IsLusinTopSpace`. -/
theorem IsLusinTopSpace.pi {ι : Type*} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsLusinTopSpace (X i)] :
    IsLusinTopSpace (Π i, X i) := by
  sorry

/-- Countable products preserve `IsSuslinTopSpace`. -/
theorem IsSuslinTopSpace.pi {ι : Type*} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinTopSpace (X i)] :
    IsSuslinTopSpace (Π i, X i) := by
  sorry

/-- Countable disjoint sums preserve `IsLusinTopSpace`. -/
theorem IsLusinTopSpace.sigma {ι : Type*} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsLusinTopSpace (X i)] :
    IsLusinTopSpace (Σ i, X i) := by
  sorry

/-- Countable disjoint sums preserve `IsSuslinTopSpace`. -/
theorem IsSuslinTopSpace.sigma {ι : Type*} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinTopSpace (X i)] :
    IsSuslinTopSpace (Σ i, X i) := by
  sorry

/-- Borel subsets of topological Lusin spaces are topological Lusin. -/
theorem IsLusinTopSpace.subtype_of_measurableSet {X : Type u}
    [TopologicalSpace X] [IsLusinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    IsLusinTopSpace A := by
  sorry

/-- Analytic graph theorem between topological Suslin Borel spaces (D&M A III.22, III.68). -/
theorem analyticSet_graph_iff_measurable_of_isSuslinTopSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} :
    AnalyticSet {p : X × Y | p.2 = f p.1} ↔ Measurable f := by
  sorry

/-! ### §0.2 Analytic measurable spaces and Souslin image preservation -/

/-- Analytic measurable space: countably separated measurable image of `ℕ → ℕ` (Cohn §8.6; D&M A
III.16). -/
class AnalyticMeasurableSpace (X : Type u) [MeasurableSpace X] : Prop where
  countablySeparated : CountablySeparated X
  exists_surjective : IsEmpty X ∨ ∃ f : (ℕ → ℕ) → X, Measurable f ∧ Surjective f

attribute [instance] AnalyticMeasurableSpace.countablySeparated

/-- Every topological Suslin Borel space is an `AnalyticMeasurableSpace` (D&M A III.68). -/
theorem analyticMeasurableSpace_of_isSuslinTopSpace (X : Type u)
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    AnalyticMeasurableSpace X := by
  sorry

/-- `AnalyticMeasurableSpace` instance for topological Suslin Borel spaces. -/
instance (priority := 150) IsSuslinTopSpace.instAnalyticMeasurableSpace {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    AnalyticMeasurableSpace X :=
  analyticMeasurableSpace_of_isSuslinTopSpace X

/-- Every `StandardBorelSpace` is an `AnalyticMeasurableSpace`. -/
theorem analyticMeasurableSpace_of_standardBorelSpace (X : Type u)
    [MeasurableSpace X] [StandardBorelSpace X] :
    AnalyticMeasurableSpace X := by
  sorry

/-- `AnalyticMeasurableSpace` instance for `StandardBorelSpace`. -/
instance (priority := 100) StandardBorelSpace.instAnalyticMeasurableSpace {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] :
    AnalyticMeasurableSpace X :=
  analyticMeasurableSpace_of_standardBorelSpace X

/-- Cantor analytic isomorphism for `AnalyticMeasurableSpace` (Cohn §8.6; D&M A III.20). -/
theorem analyticMeasurableSpace_iff_exists_measurableEquiv_analyticSet (X : Type u)
    [MeasurableSpace X] :
    AnalyticMeasurableSpace X ↔
      ∃ (A : Set (ℕ → Bool)), AnalyticSet A ∧ Nonempty (X ≃ᵐ A) := by
  sorry

/-- Topological Suslin characterization of `AnalyticMeasurableSpace` (D&M A III.16, III.68). -/
theorem analyticMeasurableSpace_iff_exists_isSuslinTopSpace (X : Type u) [MeasurableSpace X] :
    AnalyticMeasurableSpace X ↔ ∃ _ : TopologicalSpace X, BorelSpace X ∧ IsSuslinTopSpace X := by
  sorry

/-- Every `AnalyticMeasurableSpace` is countably generated and separates points (Cohn §8.6). -/
theorem AnalyticMeasurableSpace.countablyGenerated_and_separatesPoints (X : Type u)
    [MeasurableSpace X] [AnalyticMeasurableSpace X] :
    CountablyGenerated X ∧ SeparatesPoints X := by
  sorry

/-- Binary products preserve `AnalyticMeasurableSpace` across universes (Cohn §8.6). -/
theorem AnalyticMeasurableSpace.prod (X : Type u) (Y : Type v)
    [MeasurableSpace X] [AnalyticMeasurableSpace X]
    [MeasurableSpace Y] [AnalyticMeasurableSpace Y] :
    AnalyticMeasurableSpace (X × Y) := by
  sorry

/-- Countable products preserve `AnalyticMeasurableSpace`. -/
theorem AnalyticMeasurableSpace.pi {ι : Type*} [Countable ι] {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] [∀ i, AnalyticMeasurableSpace (X i)] :
    AnalyticMeasurableSpace (Π i, X i) := by
  sorry

/-- Countable disjoint sums preserve `AnalyticMeasurableSpace`. -/
theorem AnalyticMeasurableSpace.sigma {ι : Type*} [Countable ι] {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] [∀ i, AnalyticMeasurableSpace (X i)] :
    AnalyticMeasurableSpace (Σ i, X i) := by
  sorry

/-- Measurable subsets preserve `AnalyticMeasurableSpace`. -/
theorem AnalyticMeasurableSpace.subtype_of_measurableSet {X : Type u}
    [MeasurableSpace X] [AnalyticMeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    AnalyticMeasurableSpace A := by
  sorry

/-- Souslin image preservation for `AnalyticMeasurableSpace` (D&M A III.18, III.21; Cohn §8.6). -/
theorem AnalyticMeasurableSpace.of_measurable_surjective {X : Type u} {Y : Type v}
    [MeasurableSpace X] [AnalyticMeasurableSpace X]
    [MeasurableSpace Y] [CountablySeparated Y]
    {f : X → Y} (hf : Measurable f) (hsurj : Surjective f) :
    AnalyticMeasurableSpace Y := by
  sorry

end Layer0

/-! ## Layer 1: Polish and standard Borel spaces of probability measures, measure-valued
disintegration, and integration functionals -/

section Layer1

/-! ### §1.1 Completeness of the Lévy–Prokhorov metric and Polish and standard Borel structure of
`ProbabilityMeasure` and `FiniteMeasure` -/

/-- Weak embedding of pushforwards along topological embeddings (Billingsley Thm. 2.1; Bogachev II
Thm. 8.2.3; B&S Lem. 7.10). -/
theorem isEmbedding_probabilityMeasure_map {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [HasOuterApproxClosed Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : IsEmbedding f) :
    IsEmbedding (fun P : ProbabilityMeasure X ↦ P.map f) := by
  sorry

/-- Laws concentrated on a `Gδ` set form a `Gδ` set (B&S Prop. 7.23; Kechris Thm. 17.23). -/
theorem isGδ_setOf_probabilityMeasure_apply_eq_one_of_isGδ {Y : Type u}
    [TopologicalSpace Y] [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set Y} (hs : IsGδ s) :
    IsGδ {P : ProbabilityMeasure Y | (P : Measure Y) s = 1} := by
  sorry

/-- Polish embedding induces a weak embedding with `Gδ` range (B&S Lem. 7.10, Prop. 7.23; Kechris
Thm. 17.23). -/
theorem isEmbedding_and_isGδ_range_map_probabilityMeasure {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : X → Y} (he : IsEmbedding e) :
    IsEmbedding (fun P : ProbabilityMeasure X ↦ P.map e) ∧
      Set.range (fun P : ProbabilityMeasure X ↦ P.map e) =
        {Q : ProbabilityMeasure Y | (Q : Measure Y) (Set.range e) = 1} ∧
      IsGδ (Set.range (fun P : ProbabilityMeasure X ↦ P.map e)) := by
  sorry

/-- Lévy–Prokhorov completeness on `ProbabilityMeasure X` (Billingsley Thm. 6.8; Bogachev II Thm.
8.9.4). -/
theorem completeSpace_levyProkhorov_probabilityMeasure (X : Type u)
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) := by
  sorry

/-- `CompleteSpace` instance for `LevyProkhorov (ProbabilityMeasure X)`. -/
instance instCompleteSpaceLevyProkhorovProbabilityMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) :=
  completeSpace_levyProkhorov_probabilityMeasure X

/-- Lévy–Prokhorov completeness on `FiniteMeasure X` (Bogachev II Thm. 8.9.4). -/
theorem completeSpace_levyProkhorov_finiteMeasure (X : Type u)
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (FiniteMeasure X)) := by
  sorry

/-- `CompleteSpace` instance for `LevyProkhorov (FiniteMeasure X)`. -/
instance instCompleteSpaceLevyProkhorovFiniteMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (FiniteMeasure X)) :=
  completeSpace_levyProkhorov_finiteMeasure X

/-- Complete metrizability of `ProbabilityMeasure X` (B&S Prop. 7.23). -/
theorem isCompletelyMetrizableSpace_probabilityMeasure (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsCompletelyMetrizableSpace (ProbabilityMeasure X) := by
  sorry

/-- Polishness of `ProbabilityMeasure X` (B&S Prop. 7.23; Kechris Thm. 17.23). -/
theorem polishSpace_probabilityMeasure (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure X) := by
  sorry

/-- `PolishSpace` instance for `ProbabilityMeasure X`. -/
instance instPolishSpaceProbabilityMeasure {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure X) :=
  polishSpace_probabilityMeasure X

/-- Standard Borel structure of `ProbabilityMeasure X` (B&S Cor. 7.25.1; Kechris Thms.
17.23–17.24). -/
theorem standardBorelSpace_probabilityMeasure (X : Type u)
    [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) := by
  sorry

/-- `StandardBorelSpace` instance for `ProbabilityMeasure X`. -/
instance instStandardBorelSpaceProbabilityMeasure {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) :=
  standardBorelSpace_probabilityMeasure X

/-- Cemetery-point weak homeomorphism and measurable equivalence for `FiniteMeasure X`. -/
theorem exists_finiteMeasure_cemetery_homeomorph (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    let _ : OpensMeasurableSpace (X ⊕ Unit) :=
      ⟨MeasurableSpace.generateFrom_le fun _ hs ↦
        ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩⟩
    ∃ e : FiniteMeasure X ≃ₜ {Q : ProbabilityMeasure (X ⊕ Unit) //
        0 < (Q : Measure (X ⊕ Unit)) {Sum.inr ()}},
      Measurable e ∧ Measurable e.symm ∧
      ∀ μ, ((e μ).val : Measure (X ⊕ Unit)) =
        (1 + (μ : Measure X) Set.univ)⁻¹ •
          ((μ : Measure X).map Sum.inl + Measure.dirac (Sum.inr ())) := by
  sorry

/-- Giry–Borel identification on `FiniteMeasure X` for Polish Borel `X`. -/
theorem borelSpace_finiteMeasure (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    BorelSpace (FiniteMeasure X) := by
  sorry

/-- Polishness of `FiniteMeasure X` (Bogachev II Thm. 8.9.4; Kechris Thm. 17.23). -/
theorem polishSpace_finiteMeasure (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (FiniteMeasure X) := by
  sorry

/-- `PolishSpace` instance for `FiniteMeasure X`. -/
instance instPolishSpaceFiniteMeasure {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (FiniteMeasure X) :=
  polishSpace_finiteMeasure X

/-- Standard Borel structure of `FiniteMeasure X` (Kechris Thms. 17.23–17.24). -/
theorem standardBorelSpace_finiteMeasure (X : Type u)
    [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (FiniteMeasure X) := by
  sorry

/-- `StandardBorelSpace` instance for `FiniteMeasure X`. -/
instance instStandardBorelSpaceFiniteMeasure {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (FiniteMeasure X) :=
  standardBorelSpace_finiteMeasure X

/-- Joint weak continuity of `ProbabilityMeasure.convexComb`. -/
theorem continuous_convexComb (X : Type u)
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Continuous (fun p : I × ProbabilityMeasure X × ProbabilityMeasure X ↦
      ProbabilityMeasure.convexComb
        (a := ENNReal.ofReal (p.1 : ℝ)) (b := ENNReal.ofReal (1 - (p.1 : ℝ)))
        (by
          rw [← ENNReal.ofReal_add p.1.2.1 (sub_nonneg.mpr p.1.2.2), add_sub_cancel,
            ENNReal.ofReal_one])
        p.2.1 p.2.2) := by
  sorry

/-- Giry monad multiplication on `ProbabilityMeasure` (Giry; Kechris §17.E). -/
def barycenter {X : Type u} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) : ProbabilityMeasure X :=
  ⟨(M : Measure (ProbabilityMeasure X)).bind (fun P : ProbabilityMeasure X ↦ (P : Measure X)),
    isProbabilityMeasure_bind measurable_subtypeVal.aemeasurable (ae_of_all _ fun P ↦ P.prop)⟩

/-- Giry measurability of `barycenter` (Giry). -/
theorem measurable_barycenter (X : Type u) [MeasurableSpace X] :
    Measurable (barycenter (X := X)) := by
  sorry

/-- Giry monad unit law `barycenter (diracProba P) = P`. -/
theorem barycenter_diracProba {X : Type u} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    barycenter (diracProba P) = P := by
  sorry

/-- Giry monad associativity law for `barycenter`. -/
theorem barycenter_map_barycenter {X : Type u} [MeasurableSpace X]
    (ℳ : ProbabilityMeasure (ProbabilityMeasure (ProbabilityMeasure X))) :
    barycenter (ℳ.map (barycenter (X := X))) = barycenter (barycenter ℳ) := by
  sorry

/-- Lebesgue integration against `barycenter M`. -/
theorem lintegral_barycenter {X : Type u} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(barycenter M : Measure X) =
      ∫⁻ P, (∫⁻ x, f x ∂(P : Measure X)) ∂(M : Measure (ProbabilityMeasure X)) := by
  sorry

/-- Bochner integration of bounded continuous functions against `barycenter M`. -/
theorem integral_barycenter {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (M : ProbabilityMeasure (ProbabilityMeasure X)) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(barycenter M : Measure X) =
      ∫ P, (∫ x, f x ∂(P : Measure X)) ∂(M : Measure (ProbabilityMeasure X)) := by
  sorry

/-- Weak continuity of `barycenter` (Giry; Kechris §17.E). -/
theorem continuous_barycenter (X : Type u)
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    [HereditarilyLindelofSpace (ProbabilityMeasure X)] :
    Continuous (barycenter (X := X)) := by
  sorry

/-! ### §1.2 Measure-valued Markov kernels and regular conditional probability distributions -/

/-- Markov kernel associated to a measurable map `α → ProbabilityMeasure Ω`. -/
def ofProbabilityMeasure {α : Type u} {Ω : Type v} [MeasurableSpace α] [MeasurableSpace Ω]
    (p : α → ProbabilityMeasure Ω) (hp : Measurable p) : Kernel α Ω where
  toFun a := (p a : Measure Ω)
  measurable' := measurable_subtypeVal.comp hp

/-- `IsMarkovKernel` instance for `ofProbabilityMeasure p hp`. -/
instance isMarkovKernel_ofProbabilityMeasure {α : Type u} {Ω : Type v}
    [MeasurableSpace α] [MeasurableSpace Ω]
    (p : α → ProbabilityMeasure Ω) (hp : Measurable p) :
    IsMarkovKernel (ofProbabilityMeasure p hp) :=
  ⟨fun a ↦ (p a).prop⟩

/-- Pointwise evaluation of `ofProbabilityMeasure`. -/
@[simp]
theorem ofProbabilityMeasure_apply {α : Type u} {Ω : Type v}
    [MeasurableSpace α] [MeasurableSpace Ω]
    (p : α → ProbabilityMeasure Ω) (hp : Measurable p) (a : α) :
    ofProbabilityMeasure p hp a = (p a : Measure Ω) :=
  rfl

/-- Equivalence between Markov kernels and measurable `ProbabilityMeasure`-valued maps. -/
def markovKernelEquivMeasurableProbabilityMeasure (α : Type u) (Ω : Type v)
    [MeasurableSpace α] [MeasurableSpace Ω] :
    {κ : Kernel α Ω // IsMarkovKernel κ} ≃ {p : α → ProbabilityMeasure Ω // Measurable p} where
  toFun κ := ⟨@Kernel.probabilityMeasure α Ω _ _ κ.1 κ.2,
    @Kernel.measurable_probabilityMeasure α Ω _ _ κ.1 κ.2⟩
  invFun p := ⟨ofProbabilityMeasure p.1 p.2, isMarkovKernel_ofProbabilityMeasure p.1 p.2⟩
  left_inv κ := by
    apply Subtype.ext
    ext a : 1
    exact @Kernel.probabilityMeasure_toMeasure α Ω _ _ κ.1 κ.2 a
  right_inv p := by
    apply Subtype.ext
    funext a
    apply ProbabilityMeasure.toMeasure_injective
    exact @Kernel.probabilityMeasure_toMeasure α Ω _ _
      (ofProbabilityMeasure p.1 p.2) (isMarkovKernel_ofProbabilityMeasure p.1 p.2) a

/-- Bundled regular conditional probability `β → ProbabilityMeasure Ω`. -/
def condProbabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ] : β → ProbabilityMeasure Ω :=
  ρ.condKernel.probabilityMeasure

/-- Bundled regular conditional distribution of `Y` given `X`. -/
def condDistribProbabilityMeasure {α : Type u} {β : Type v} {Ω : Type w}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (Y : α → Ω) (X : α → β) (μ : Measure α) [IsFiniteMeasure μ] :
    β → ProbabilityMeasure Ω :=
  (condDistrib Y X μ).probabilityMeasure

/-- Giry measurability of `condProbabilityMeasure ρ`. -/
theorem measurable_condProbabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ] :
    Measurable (condProbabilityMeasure ρ) :=
  ρ.condKernel.measurable_probabilityMeasure

/-- Giry measurability of `condDistribProbabilityMeasure Y X μ`. -/
theorem measurable_condDistribProbabilityMeasure {α : Type u} {β : Type v} {Ω : Type w}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (Y : α → Ω) (X : α → β) (μ : Measure α) [IsFiniteMeasure μ] :
    Measurable (condDistribProbabilityMeasure Y X μ) :=
  (condDistrib Y X μ).measurable_probabilityMeasure

/-- Disintegration identity and a.e. uniqueness of `condProbabilityMeasure ρ` (B&S Cor. 7.27.2; Cohn
§10.4). -/
theorem condProbabilityMeasure_spec {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ] :
    Measurable (condProbabilityMeasure ρ) ∧
      (∀ s : Set (β × Ω), MeasurableSet s →
        ∫⁻ b, (condProbabilityMeasure ρ b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) ∧
      ∀ (Q : β → ProbabilityMeasure Ω), Measurable Q →
        (∀ s : Set (β × Ω), MeasurableSet s →
          ∫⁻ b, (Q b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) →
        Q =ᵐ[ρ.fst] condProbabilityMeasure ρ := by
  sorry

/-- Almost-everywhere uniqueness of measure-valued disintegrations (B&S Prop. 7.27). -/
theorem ae_eq_condProbabilityMeasure_of_compProd {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ]
    {p : β → ProbabilityMeasure Ω} (hp : Measurable p)
    (hρ : ρ.fst ⊗ₘ ofProbabilityMeasure p hp = ρ) :
    p =ᵐ[ρ.fst] condProbabilityMeasure ρ := by
  sorry

/-- σ-finite regular conditional probability as a `ProbabilityMeasure`-valued map (Cohn §10.4). -/
theorem exists_condProbabilityMeasure_of_sigmaFinite {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [SigmaFinite ρ.fst] :
    ∃ Q : β → ProbabilityMeasure Ω,
      Measurable Q ∧
      (∀ s : Set (β × Ω), MeasurableSet s →
        ∫⁻ b, (Q b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) ∧
      ∀ (Q' : β → ProbabilityMeasure Ω), Measurable Q' →
        (∀ s : Set (β × Ω), MeasurableSet s →
          ∫⁻ b, (Q' b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) →
        Q' =ᵐ[ρ.fst] Q := by
  sorry

/-- Regular conditional probability given `m ≤ m₀` (Cohn §10.4; Kallenberg Thm. 8.5). -/
theorem exists_regularCondProb_subSigmaAlgebra {Ω : Type u}
    (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (hm : m ≤ m₀) (P : Measure Ω) [@SigmaFinite Ω m (P.trim hm)] :
    ∃ Q : Ω → ProbabilityMeasure Ω,
      @Measurable Ω (ProbabilityMeasure Ω) m inferInstance Q ∧
      (∀ A B : Set Ω, MeasurableSet[m] A → MeasurableSet[m₀] B →
        ∫⁻ ω in A, (Q ω : Measure Ω) B ∂P = P (A ∩ B)) ∧
      (∀ f : Ω → ℝ, Integrable f P →
        P[f | m] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(Q ω : Measure Ω)) ∧
      ∀ Q' : Ω → ProbabilityMeasure Ω,
        @Measurable Ω (ProbabilityMeasure Ω) m inferInstance Q' →
        (∀ A B : Set Ω, MeasurableSet[m] A → MeasurableSet[m₀] B →
          ∫⁻ ω in A, (Q' ω : Measure Ω) B ∂P = P (A ∩ B)) →
        Q' =ᵐ[P] Q := by
  sorry

/-- Iterated σ-finite disintegration on `β × ProbabilityMeasure Ω`. -/
theorem exists_disintegration_probabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × ProbabilityMeasure Ω)) [SigmaFinite ρ.fst] :
    ∃ Q : β → ProbabilityMeasure (ProbabilityMeasure Ω),
      Measurable Q ∧
      ∀ s : Set (β × ProbabilityMeasure Ω), MeasurableSet s →
        ∫⁻ b, (Q b : Measure (ProbabilityMeasure Ω)) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s := by
  sorry

/-- Finite disintegration identity on `β × ProbabilityMeasure Ω`. -/
theorem compProd_fst_condProbabilityMeasure_probabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [hΩ : Nonempty Ω]
    (Ξ : Measure (β × ProbabilityMeasure Ω)) [IsFiniteMeasure Ξ] :
    haveI : Nonempty (ProbabilityMeasure Ω) :=
      hΩ.map fun ω ↦ ⟨Measure.dirac ω, Measure.dirac.isProbabilityMeasure⟩
    Ξ.fst ⊗ₘ ofProbabilityMeasure (condProbabilityMeasure Ξ)
      (measurable_condProbabilityMeasure Ξ) = Ξ := by
  sorry

/-! ### §1.3 Extended `EReal` integration and parametric measurability and semicontinuity -/

/-- Upper addition on `EReal` with `erealUpperAdd ⊤ ⊥ = ⊤` (B&S §7.4.4, §7.7). -/
def erealUpperAdd (a b : EReal) : EReal :=
  -((-a) + (-b))

/-- Extended `EReal` integral adopting `∞ − ∞ = +∞` (B&S §7.4.4). -/
def erealIntegral {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) (f : Y → EReal) : EReal :=
  if ∫⁻ y, (f y).toENNReal ∂μ = ∞ then ⊤
  else ((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Positive/negative part decomposition of `erealIntegral` via `erealUpperAdd`. -/
theorem erealIntegral_eq_erealUpperAdd {Y : Type u} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → EReal) :
    erealIntegral μ f =
      erealUpperAdd ((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal)
        (-((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)) := by
  sorry

/-- Agreement of `erealIntegral` with the Bochner integral. -/
theorem erealIntegral_coe_eq_integral {Y : Type u} [MeasurableSpace Y]
    (μ : Measure Y) {f : Y → ℝ} (hf : Integrable f μ) :
    erealIntegral μ (fun y ↦ (f y : EReal)) = ((∫ y, f y ∂μ : ℝ) : EReal) := by
  sorry

/-- Additivity of `erealIntegral` under `erealUpperAdd` with one-sided finiteness. -/
theorem erealIntegral_upperAdd {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}
    {f g : Y → EReal} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfin : (∫⁻ y, (-f y).toENNReal ∂μ < ⊤ ∧ ∫⁻ y, (-g y).toENNReal ∂μ < ⊤) ∨
      (∫⁻ y, (f y).toENNReal ∂μ < ⊤ ∧ ∫⁻ y, (g y).toENNReal ∂μ < ⊤)) :
    erealIntegral μ (fun y ↦ erealUpperAdd (f y) (g y)) =
      erealUpperAdd (erealIntegral μ f) (erealIntegral μ g) := by
  sorry

/-- Joint Giry measurability of parametric `lintegral` (B&S Prop. 7.29). -/
theorem measurable_lintegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : X × ProbabilityMeasure Y ↦ ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y)) := by
  sorry

/-- Joint Giry measurability of parametric `erealIntegral` (B&S Prop. 7.29). -/
theorem measurable_erealIntegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → EReal} (hf : Measurable f) :
    Measurable (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- Measurability of s-finite kernel `erealIntegral` (B&S Prop. 7.29). -/
theorem measurable_kernel_erealIntegral {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsSFiniteKernel κ] {f : X × Y → EReal} (hf : Measurable f) :
    Measurable (fun x ↦ erealIntegral (κ x) (fun y ↦ f (x, y))) := by
  sorry

/-- Joint weak lower semicontinuity of parametric `lintegral` (B&S Prop. 7.31). -/
theorem lowerSemicontinuous_lintegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous
      (fun p : X × ProbabilityMeasure Y ↦ ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y)) := by
  sorry

/-- Joint weak l.s.c. of parametric `erealIntegral` for bounded-below l.s.c. `f` (B&S Prop. 7.31).
-/
theorem lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ z, (c : EReal) ≤ f z) :
    LowerSemicontinuous (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- Joint weak u.s.c. of parametric `erealIntegral` for bounded-above u.s.c. `f` (B&S Prop. 7.31).
-/
theorem upperSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddAbove
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : UpperSemicontinuous f)
    {c : ℝ} (hc : ∀ z, f z ≤ (c : EReal)) :
    UpperSemicontinuous (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- Joint weak continuity of parametric integration for bounded continuous `f` (B&S Props.
7.30–7.31). -/
theorem continuous_integral_probabilityMeasure_prod_of_bdd {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    Continuous (fun p : X × ProbabilityMeasure Y ↦ ∫ y, f (p.1, y) ∂(p.2 : Measure Y)) := by
  sorry

end Layer1

/-! ## Layer 2: The universal σ-algebra and universally measurable stochastic kernels -/

section Layer2

/-! ### §2.1 The universal σ-algebra, composition stability, and canonical measure extension -/

/-- Universal σ-algebra `⨅ P, NullMeasurableSpace P` (B&S Def. 7.18; Cohn §8.4). -/
@[instance_reducible]
def universallyMeasurableSpace {X : Type u} (m : MeasurableSpace X := by infer_instance) :
    MeasurableSpace X :=
  ⨅ P : @ProbabilityMeasure X m, @NullMeasurableSpace.instMeasurableSpace X m P

/-- Measurability of a set in `universallyMeasurableSpace m`. -/
def UniversallyMeasurableSet {X : Type u} [m : MeasurableSpace X] (s : Set X) : Prop :=
  MeasurableSet[universallyMeasurableSpace m] s

/-- Measurability from `universallyMeasurableSpace mX` to `mY` (B&S Def. 7.18). -/
def UniversallyMeasurable {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] (f : X → Y) : Prop :=
  @Measurable X Y (universallyMeasurableSpace mX) mY f

/-- The σ-algebra generated by the analytic subsets of `X`. -/
@[instance_reducible]
def analyticSigmaAlgebra (X : Type u) [TopologicalSpace X] : MeasurableSpace X :=
  MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}

/-- Inclusion `m ≤ universallyMeasurableSpace m`. -/
theorem le_universallyMeasurableSpace {X : Type u} (m : MeasurableSpace X) :
    m ≤ universallyMeasurableSpace m :=
  le_iInf fun _ _ hs ↦ hs.nullMeasurableSet

/-- Inclusion `universallyMeasurableSpace m ≤ NullMeasurableSpace μ` for s-finite `μ`. -/
theorem universallyMeasurableSpace_le_nullMeasurableSpace {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] :
    universallyMeasurableSpace m ≤ @NullMeasurableSpace.instMeasurableSpace X m μ := by
  intro s hs
  obtain ⟨ν, hfin, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous (μ := μ)
  by_cases hν0 : ν = 0
  · have hμ0 : μ = 0 := Measure.absolutelyContinuous_zero_iff.mp (hν0 ▸ hμν)
    subst hμ0
    exact NullMeasurableSet.of_null (by simp)
  · have hpos : ν Set.univ ≠ 0 := fun h ↦ hν0 (Measure.measure_univ_eq_zero.mp h)
    let P : @ProbabilityMeasure X m :=
      ⟨(ν Set.univ)⁻¹ • ν, ⟨by simp [ENNReal.inv_mul_cancel hpos (measure_ne_top ν _)]⟩⟩
    have hνP : ν ≪ (P : @Measure X m) := by
      intro t ht
      have hmul : (ν Set.univ)⁻¹ * ν t = 0 := ht
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd (ENNReal.inv_eq_zero.mp h1) (measure_ne_top ν _)
      · exact h2
    exact NullMeasurableSet.mono_ac (MeasurableSpace.measurableSet_iInf.mp hs P) (hμν.trans hνP)

/-- Characterization of `UniversallyMeasurableSet` over all probability measures. -/
theorem universallyMeasurableSet_iff_forall_probabilityMeasure {X : Type u}
    [m : MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ P : ProbabilityMeasure X, NullMeasurableSet s (P : Measure X) :=
  MeasurableSpace.measurableSet_iInf

/-- Characterization of `UniversallyMeasurableSet` over all finite measures. -/
theorem universallyMeasurableSet_iff_forall_isFiniteMeasure {X : Type u}
    [MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ (μ : Measure X) [IsFiniteMeasure μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ universallyMeasurableSpace_le_nullMeasurableSpace μ s hs,
    fun h ↦ MeasurableSpace.measurableSet_iInf.mpr fun P ↦ h (P : Measure X)⟩

/-- Characterization of `UniversallyMeasurableSet` over all σ-finite measures. -/
theorem universallyMeasurableSet_iff_forall_sigmaFinite {X : Type u}
    [MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ (μ : Measure X) [SigmaFinite μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ universallyMeasurableSpace_le_nullMeasurableSpace μ s hs,
    fun h ↦ MeasurableSpace.measurableSet_iInf.mpr fun P ↦ h (P : Measure X)⟩

/-- Characterization of `UniversallyMeasurableSet` over all s-finite measures. -/
theorem universallyMeasurableSet_iff_forall_sFinite {X : Type u}
    [MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ (μ : Measure X) [SFinite μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ universallyMeasurableSpace_le_nullMeasurableSpace μ s hs,
    fun h ↦ MeasurableSpace.measurableSet_iInf.mpr fun P ↦ h (P : Measure X)⟩

/-- Canonical extension of s-finite `μ` to `universallyMeasurableSpace m` (B&S Lem. 7.26). -/
def universalExtension {X : Type u} {m : MeasurableSpace X} (μ : @Measure X m) [SFinite μ] :
    @Measure X (universallyMeasurableSpace m) :=
  @Measure.trim X (universallyMeasurableSpace m) (@NullMeasurableSpace.instMeasurableSpace X m μ)
    μ.completion (universallyMeasurableSpace_le_nullMeasurableSpace μ)

/-- Evaluation of `universalExtension μ` on universally measurable sets. -/
theorem universalExtension_apply {X : Type u} {m : MeasurableSpace X} (μ : @Measure X m)
    [SFinite μ] {s : Set X} (hs : MeasurableSet[universallyMeasurableSpace m] s) :
    universalExtension μ s = μ s :=
  MeasureTheory.trim_measurableSet_eq (universallyMeasurableSpace_le_nullMeasurableSpace μ) hs

/-- `IsProbabilityMeasure` instance for `universalExtension μ`. -/
instance instIsProbabilityMeasure_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure X (universallyMeasurableSpace m) (universalExtension μ) :=
  ⟨by rw [universalExtension_apply μ (@MeasurableSet.univ X (universallyMeasurableSpace m))]; simp⟩

/-- `IsFiniteMeasure` instance for `universalExtension μ`. -/
instance instIsFiniteMeasure_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [IsFiniteMeasure μ] :
    @IsFiniteMeasure X (universallyMeasurableSpace m) (universalExtension μ) :=
  ⟨by
    rw [universalExtension_apply μ (@MeasurableSet.univ X (universallyMeasurableSpace m))]
    exact measure_lt_top μ Set.univ⟩

/-- S-finiteness of `universalExtension μ`. -/
theorem sFinite_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] :
    @SFinite X (universallyMeasurableSpace m) (universalExtension μ) := by
  let _ : MeasurableSpace X := universallyMeasurableSpace m
  refine ⟨⟨fun n ↦ universalExtension (sfiniteSeq μ n),
    fun n ↦ instIsFiniteMeasure_universalExtension (sfiniteSeq μ n), ?_⟩⟩
  ext s hs
  rw [Measure.sum_apply _ hs, universalExtension_apply μ hs]
  conv_lhs => rw [← sum_sfiniteSeq μ]
  have hsum : ∀ n, universalExtension (sfiniteSeq μ n) s = sfiniteSeq μ n s :=
    fun n ↦ universalExtension_apply (sfiniteSeq μ n) hs
  simp_rw [hsum]
  exact Measure.sum_apply_of_countable (sfiniteSeq μ) s

/-- `SFinite` instance for `universalExtension μ`. -/
instance instSFinite_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] :
    @SFinite X (universallyMeasurableSpace m) (universalExtension μ) :=
  sFinite_universalExtension μ

/-- Uniqueness of `universalExtension μ` among extensions trimming to `μ` (B&S Lem. 7.26). -/
theorem eq_universalExtension_of_trim_eq {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] (ν : @Measure X (universallyMeasurableSpace m))
    (hν : ν.trim (le_universallyMeasurableSpace m) = μ) :
    ν = universalExtension μ := by
  sorry

/-- Raw-measure `lintegral` agreement for `universalExtension μ`. -/
theorem lintegral_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] {f : X → ℝ≥0∞} (hf : UniversallyMeasurable f) :
    ∫⁻ x, f x ∂(universalExtension μ) = ∫⁻ x, f x ∂μ := by
  sorry

/-- Raw-measure `erealIntegral` agreement for `universalExtension μ`. -/
theorem erealIntegral_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] {f : X → EReal} (hf : UniversallyMeasurable f) :
    @erealIntegral X (universallyMeasurableSpace m) (universalExtension μ) f =
      erealIntegral μ f := by
  sorry

/-- Idempotence of `universallyMeasurableSpace` (cf. B&S Lem. 7.26). -/
theorem universallyMeasurableSpace_idem {X : Type u} (m : MeasurableSpace X) :
    universallyMeasurableSpace (universallyMeasurableSpace m) = universallyMeasurableSpace m := by
  sorry

/-- Souslin-operation closure of `universallyMeasurableSpace m` (Fremlin 431A, 434D; D&M A III.28,
III.33(a)). -/
theorem universallyMeasurableSet_souslinOperation {X : Type u} [MeasurableSpace X]
    {f : List ℕ → Set X} (hf : ∀ l, UniversallyMeasurableSet (f l)) :
    UniversallyMeasurableSet
      (⋃ a : ℕ → ℕ, ⋂ n : ℕ, f (List.ofFn fun i : Fin (n + 1) ↦ a i)) := by
  sorry

/-- Inclusion of Borel sets in `analyticSigmaAlgebra X` on Polish Borel spaces. -/
theorem borel_le_analyticSigmaAlgebra (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [mX : MeasurableSpace X] [BorelSpace X] :
    mX ≤ analyticSigmaAlgebra X :=
  fun _ hs ↦ MeasurableSpace.measurableSet_generateFrom hs.analyticSet

/-- Inclusion `analyticSigmaAlgebra X ≤ universallyMeasurableSpace mX` (B&S Prop. 7.42; Cohn Thm.
8.4.1). -/
theorem analyticSigmaAlgebra_le_universallyMeasurableSpace (X : Type u)
    [TopologicalSpace X] [T2Space X] [mX : MeasurableSpace X] [OpensMeasurableSpace X] :
    analyticSigmaAlgebra X ≤ universallyMeasurableSpace mX :=
  MeasurableSpace.generateFrom_le fun _ hT ↦
    MeasurableSpace.measurableSet_iInf.mpr fun P ↦ hT.nullMeasurableSet (P : Measure X)

/-- Universal measurability of analytic sets (Cohn Thm. 8.4.1). -/
theorem AnalyticSet.universallyMeasurableSet {X : Type u}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : AnalyticSet s) :
    UniversallyMeasurableSet s :=
  analyticSigmaAlgebra_le_universallyMeasurableSpace X s
    (MeasurableSpace.measurableSet_generateFrom hs)

/-- Measurability characterization between universal σ-algebras (B&S Prop. 7.44). -/
theorem universallyMeasurable_iff_measurable_universallyMeasurableSpace
    {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] {f : X → Y} :
    UniversallyMeasurable f ↔
      @Measurable X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY) f := by
  sorry

/-- Composition closure of universally measurable maps (B&S Prop. 7.44; Cohn §8.4). -/
theorem UniversallyMeasurable.comp {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {g : Y → Z} {f : X → Y}
    (hg : UniversallyMeasurable g) (hf : UniversallyMeasurable f) :
    UniversallyMeasurable (g ∘ f) :=
  Measurable.comp hg (universallyMeasurable_iff_measurable_universallyMeasurableSpace.mp hf)

/-- Inclusion `(𝒰(X) ⊗ 𝒰(Y)) ≤ 𝒰(X × Y)`. -/
theorem prod_universallyMeasurableSpace_le {X : Type u} {Y : Type v}
    (mX : MeasurableSpace X) (mY : MeasurableSpace Y) :
    (universallyMeasurableSpace mX).prod (universallyMeasurableSpace mY) ≤
      universallyMeasurableSpace (mX.prod mY) := by
  sorry

/-- Strict product inclusion `(𝒰(X) ⊗ 𝒰(Y)) < 𝒰(X × Y)` (cf. B&S §7.4; Kechris Thm. 14.2,
§26.A). -/
theorem prod_universallyMeasurableSpace_lt {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [mX : MeasurableSpace X] [BorelSpace X] [Uncountable X]
    [TopologicalSpace Y] [PolishSpace Y] [mY : MeasurableSpace Y] [BorelSpace Y] [Uncountable Y] :
    (universallyMeasurableSpace mX).prod (universallyMeasurableSpace mY) <
      universallyMeasurableSpace (mX.prod mY) := by
  sorry

/-- Universal measurability of standard Borel projections (Cohn Prop. 8.4.4). -/
theorem isUniversallyMeasurableSet_image_snd {X : Type u} {Ω : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Ω]
    {s : Set (X × Ω)} (hs : MeasurableSet s) :
    UniversallyMeasurableSet (Prod.snd '' s) :=
  MeasurableSpace.measurableSet_iInf.mpr fun P ↦
    hs.nullMeasurableSet_image_snd (μ := (P : Measure Ω))

/-! ### §2.2 Universally measurable stochastic kernels, composition, and Fubini–Tonelli -/

/-- Universally measurable kernel `universallyMeasurableSpace mX → mY` (B&S Defs. 7.12, 7.18). -/
abbrev UMKernel (X : Type u) (Y : Type v) [mX : MeasurableSpace X] [mY : MeasurableSpace Y] :
    Type _ :=
  @Kernel X Y (universallyMeasurableSpace mX) mY

/-- Fiber evaluation of `κ : UMKernel X Y` at `x : X`. -/
def UMKernel.eval {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) (x : X) : Measure Y :=
  @Kernel.toFun X Y (universallyMeasurableSpace mX) mY κ x

/-- S-finiteness of every fiber `UMKernel.eval κ x`. -/
theorem UMKernel.sFinite_eval {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] (x : X) :
    SFinite (UMKernel.eval κ x) :=
  @IsSFiniteKernel.sfinite X Y (universallyMeasurableSpace mX) mY κ _ x

/-- Universal measurability of fiberwise `universalExtension` (B&S Lem. 7.28, Prop. 7.46). -/
theorem measurable_universalExtension_umKernel {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    @Measurable X (@Measure Y (universallyMeasurableSpace mY))
      (universallyMeasurableSpace mX)
      (@Measure.instMeasurableSpace Y (universallyMeasurableSpace mY))
      (fun x ↦ universalExtension (UMKernel.eval κ x)) := by
  sorry

/-- Canonical lift of s-finite `UMKernel` to `universallyMeasurableSpace mY`. -/
def UMKernel.universalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @Kernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY) :=
  @Kernel.mk X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
    (fun x ↦
      haveI : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
      universalExtension (UMKernel.eval κ x))
    (measurable_universalExtension_umKernel κ)

/-- `IsMarkovKernel` instance for `UMKernel.universalLift`. -/
instance UMKernel.instIsMarkovKernelUniversalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsMarkovKernel κ] :
    @IsMarkovKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) :=
  ⟨fun x ↦ by
    have : IsProbabilityMeasure (UMKernel.eval κ x) :=
      @IsMarkovKernel.isProbabilityMeasure X Y (universallyMeasurableSpace mX) mY κ _ x
    exact instIsProbabilityMeasure_universalExtension (UMKernel.eval κ x)⟩

/-- `IsFiniteKernel` instance for `UMKernel.universalLift`. -/
instance UMKernel.instIsFiniteKernelUniversalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsFiniteKernel κ] :
    @IsFiniteKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) :=
  ⟨@Kernel.bound X Y (universallyMeasurableSpace mX) mY κ,
    @Kernel.bound_lt_top X Y (universallyMeasurableSpace mX) mY κ _, fun x ↦ by
    have : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
    change universalExtension (UMKernel.eval κ x) Set.univ ≤ _
    rw [universalExtension_apply (UMKernel.eval κ x)
      (@MeasurableSet.univ Y (universallyMeasurableSpace mY))]
    exact @Kernel.measure_le_bound X Y (universallyMeasurableSpace mX) mY κ x Set.univ⟩

/-- S-finiteness of `UMKernel.universalLift`. -/
theorem UMKernel.isSFiniteKernel_universalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @IsSFiniteKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) := by
  sorry

/-- `IsSFiniteKernel` instance for `UMKernel.universalLift`. -/
instance UMKernel.instIsSFiniteKernelUniversalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @IsSFiniteKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) :=
  UMKernel.isSFiniteKernel_universalLift κ

/-- Composition of s-finite universally measurable kernels (B&S Props. 7.45–7.46). -/
def UMKernel.umComp {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (η : UMKernel Y Z) [IsSFiniteKernel η]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    UMKernel X Z :=
  @Kernel.comp X Y Z (universallyMeasurableSpace mX) (universallyMeasurableSpace mY) mZ
    η (UMKernel.universalLift κ)

/-- `IsSFiniteKernel` instance for `UMKernel.umComp`. -/
instance UMKernel.instIsSFiniteKernelUmComp {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (η : UMKernel Y Z) [IsSFiniteKernel η]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    IsSFiniteKernel (UMKernel.umComp η κ) := by
  unfold UMKernel.umComp
  infer_instance

/-- `IsMarkovKernel` instance for `UMKernel.umComp`. -/
instance UMKernel.instIsMarkovKernelUmComp {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (η : UMKernel Y Z) [IsMarkovKernel η]
    (κ : UMKernel X Y) [IsMarkovKernel κ] :
    IsMarkovKernel (UMKernel.umComp η κ) := by
  unfold UMKernel.umComp
  infer_instance

/-- Set evaluation of `UMKernel.umComp η κ` via `universalExtension`. -/
theorem UMKernel.umComp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (η : UMKernel Y Z) [IsSFiniteKernel η]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (x : X) {s : Set Z} (hs : MeasurableSet s) :
    haveI : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
    UMKernel.eval (UMKernel.umComp η κ) x s =
      ∫⁻ y, UMKernel.eval η y s ∂(universalExtension (UMKernel.eval κ x)) := by
  sorry

/-- Associativity of `UMKernel.umComp`. -/
theorem UMKernel.umComp_assoc {W : Type*} {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ξ : UMKernel Y Z) [IsSFiniteKernel ξ]
    (η : UMKernel X Y) [IsSFiniteKernel η]
    (κ : UMKernel W X) [IsSFiniteKernel κ] :
    UMKernel.umComp (UMKernel.umComp ξ η) κ = UMKernel.umComp ξ (UMKernel.umComp η κ) := by
  sorry

/-- Fiberwise joint measure on `Y × Z` for `UMKernel.umCompProd`. -/
def umCompProdMeasure {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] (x : X) :
    Measure (Y × Z) :=
  haveI : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
  @Measure.bind Y (Y × Z) (universallyMeasurableSpace mY) (@Prod.instMeasurableSpace Y Z mY mZ)
    (universalExtension (UMKernel.eval κ x))
    (fun y ↦ (UMKernel.eval η (x, y)).map (Prod.mk y))

/-- Universal measurability of `umCompProdMeasure κ η` (B&S Props. 7.45–7.46). -/
theorem measurable_umCompProdMeasure {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] :
    @Measurable X (Measure (Y × Z)) (universallyMeasurableSpace mX) _
      (umCompProdMeasure κ η) := by
  sorry

/-- Composition-product of s-finite universally measurable kernels (B&S Props. 7.45–7.46). -/
def UMKernel.umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] :
    UMKernel X (Y × Z) :=
  @Kernel.mk X (Y × Z) (universallyMeasurableSpace mX) (@Prod.instMeasurableSpace Y Z mY mZ)
    (umCompProdMeasure κ η) (measurable_umCompProdMeasure κ η)

/-- Markov preservation for `UMKernel.umCompProd`. -/
theorem isMarkovKernel_umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsMarkovKernel κ]
    (η : UMKernel (X × Y) Z) [IsMarkovKernel η] :
    IsMarkovKernel (UMKernel.umCompProd κ η) := by
  sorry

/-- `IsMarkovKernel` instance for `UMKernel.umCompProd`. -/
instance UMKernel.instIsMarkovKernelUmCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsMarkovKernel κ]
    (η : UMKernel (X × Y) Z) [IsMarkovKernel η] :
    IsMarkovKernel (UMKernel.umCompProd κ η) :=
  isMarkovKernel_umCompProd κ η

/-- Finite-kernel preservation for `UMKernel.umCompProd`. -/
theorem isFiniteKernel_umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsFiniteKernel η] :
    IsFiniteKernel (UMKernel.umCompProd κ η) := by
  sorry

/-- `IsFiniteKernel` instance for `UMKernel.umCompProd`. -/
instance UMKernel.instIsFiniteKernelUmCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsFiniteKernel η] :
    IsFiniteKernel (UMKernel.umCompProd κ η) :=
  isFiniteKernel_umCompProd κ η

/-- S-finite preservation for `UMKernel.umCompProd`. -/
theorem isSFiniteKernel_umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] :
    IsSFiniteKernel (UMKernel.umCompProd κ η) := by
  sorry

/-- `IsSFiniteKernel` instance for `UMKernel.umCompProd`. -/
instance UMKernel.instIsSFiniteKernelUmCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] :
    IsSFiniteKernel (UMKernel.umCompProd κ η) :=
  isSFiniteKernel_umCompProd κ η

/-- Kernel-level universally measurable Tonelli theorem (B&S Props. 7.45–7.46). -/
theorem universallyMeasurable_and_lintegral_umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η]
    {f : X × Y × Z → ℝ≥0∞} (hf : UniversallyMeasurable f) :
    haveI : ∀ x, SFinite (UMKernel.eval (UMKernel.umCompProd κ η) x) :=
      UMKernel.sFinite_eval (UMKernel.umCompProd κ η)
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    haveI : ∀ xy, SFinite (UMKernel.eval η xy) := UMKernel.sFinite_eval η
    UniversallyMeasurable (fun x ↦
      ∫⁻ yz, f (x, yz) ∂universalExtension (UMKernel.eval (UMKernel.umCompProd κ η) x)) ∧
    ∀ x, ∫⁻ yz, f (x, yz) ∂universalExtension (UMKernel.eval (UMKernel.umCompProd κ η) x) =
      ∫⁻ y, (∫⁻ z, f (x, y, z) ∂universalExtension (UMKernel.eval η (x, y)))
        ∂universalExtension (UMKernel.eval κ x) := by
  sorry

/-- Composition-product measure on `universallyMeasurableSpace (mX.prod mY)` (B&S Prop. 7.45). -/
def universalCompProd {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : Measure X) [SFinite μ]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @Measure (X × Y) (universallyMeasurableSpace (mX.prod mY)) :=
  let mU : MeasurableSpace (X × Y) := (universallyMeasurableSpace mX).prod mY
  let prod_u : @Measure (X × Y) mU :=
    @Measure.compProd X Y (universallyMeasurableSpace mX) mY (universalExtension μ) κ
  have hle : mX.prod mY ≤ mU :=
    MeasurableSpace.prod_mono (le_universallyMeasurableSpace mX) le_rfl
  let prod_base : @Measure (X × Y) (mX.prod mY) := prod_u.trim hle
  have hsf_u : @SFinite (X × Y) mU prod_u := by
    let _ : MeasurableSpace X := universallyMeasurableSpace mX
    exact inferInstance
  haveI : @SFinite (X × Y) (mX.prod mY) prod_base := by
    let _ : MeasurableSpace (X × Y) := mX.prod mY
    refine ⟨⟨fun n ↦ (@sfiniteSeq (X × Y) mU prod_u hsf_u n).trim hle, fun n ↦ ⟨?_⟩, ?_⟩⟩
    · rw [MeasureTheory.trim_measurableSet_eq hle (@MeasurableSet.univ (X × Y) (mX.prod mY))]
      exact @measure_lt_top (X × Y) mU (@sfiniteSeq (X × Y) mU prod_u hsf_u n)
        (@isFiniteMeasure_sfiniteSeq (X × Y) mU prod_u hsf_u n) Set.univ
    · ext s hs
      rw [MeasureTheory.trim_measurableSet_eq hle hs, Measure.sum_apply _ hs]
      conv_lhs => rw [← @sum_sfiniteSeq (X × Y) mU prod_u hsf_u]
      rw [Measure.sum_apply (@sfiniteSeq (X × Y) mU prod_u hsf_u) (hle s hs)]
      exact tsum_congr fun n ↦ (MeasureTheory.trim_measurableSet_eq hle hs).symm
  universalExtension prod_base

/-- Measure-level universally measurable Tonelli theorem (B&S Props. 7.45–7.46). -/
theorem lintegral_universalCompProd {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : Measure X) [SFinite μ]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    {f : X × Y → ℝ≥0∞} (hf : UniversallyMeasurable f) :
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    UniversallyMeasurable (fun x ↦ ∫⁻ y, f (x, y) ∂(universalExtension (UMKernel.eval κ x))) ∧
      ∫⁻ p, f p ∂(universalCompProd μ κ) =
        ∫⁻ x, (∫⁻ y, f (x, y) ∂(universalExtension (UMKernel.eval κ x))) ∂(universalExtension μ) := by
  sorry

/-- Universally measurable Fubini theorem for `erealIntegral` (B&S Props. 7.45–7.46). -/
theorem erealIntegral_universalCompProd {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : Measure X) [SFinite μ]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    {f : X × Y → EReal} (hf : UniversallyMeasurable f)
    (hfin : ∫⁻ p, (f p).toENNReal ∂(universalCompProd μ κ) < ⊤ ∨
      ∫⁻ p, (-f p).toENNReal ∂(universalCompProd μ κ) < ⊤) :
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    UniversallyMeasurable (fun x ↦
      @erealIntegral Y (universallyMeasurableSpace mY)
        (universalExtension (UMKernel.eval κ x)) (fun y ↦ f (x, y))) ∧
      @erealIntegral (X × Y) (universallyMeasurableSpace (mX.prod mY)) (universalCompProd μ κ) f =
        @erealIntegral X (universallyMeasurableSpace mX) (universalExtension μ)
          (fun x ↦ @erealIntegral Y (universallyMeasurableSpace mY)
            (universalExtension (UMKernel.eval κ x)) (fun y ↦ f (x, y))) := by
  sorry

/-! ### §2.3 The universally measurable Ionescu–Tulcea theorem -/

section UMIonescuTulcea

variable {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]

/-- One-step prefix transition measure extending `Iic k` by `κ k`. -/
def umStepMeasure (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    (k : ℕ) (x : Π i : Finset.Iic k, X i) :
    Measure (Π i : Finset.Iic (k + 1), X i) :=
  (UMKernel.eval (κ k) x).map (fun y ↦ IicProdIoc k (k + 1) (x, MeasurableEquiv.piSingleton k y))

/-- Universal measurability of `umStepMeasure κ k`. -/
theorem measurable_umStepMeasure
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    @Measurable (Π i : Finset.Iic k, X i) (Measure (Π i : Finset.Iic (k + 1), X i))
      (universallyMeasurableSpace inferInstance) inferInstance
      (umStepMeasure κ k) := by
  sorry

/-- One-step prefix extension kernel from `Iic k` to `Iic (k + 1)`. -/
def umStepKernel (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    UMKernel (Π i : Finset.Iic k, X i) (Π i : Finset.Iic (k + 1), X i) :=
  @Kernel.mk (Π i : Finset.Iic k, X i) (Π i : Finset.Iic (k + 1), X i)
    (universallyMeasurableSpace inferInstance) inferInstance
    (umStepMeasure κ k) (measurable_umStepMeasure κ k)

/-- Markov property of `umStepKernel κ k`. -/
theorem isMarkovKernel_umStepKernel
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    IsMarkovKernel (umStepKernel κ k) := by
  sorry

/-- `IsMarkovKernel` instance for `umStepKernel κ k`. -/
instance instIsMarkovKernelUmStepKernel
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    IsMarkovKernel (umStepKernel κ k) :=
  isMarkovKernel_umStepKernel κ k

/-- Finite-horizon partial trajectory kernel for `UMKernel`s. -/
def umPartialTraj (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a b : ℕ) :
    UMKernel (Π i : Finset.Iic a, X i) (Π i : Finset.Iic b, X i) :=
  if h : b ≤ a then
    @Kernel.deterministic (Π i : Finset.Iic a, X i) (Π i : Finset.Iic b, X i)
      (universallyMeasurableSpace inferInstance) inferInstance
      (frestrictLe₂ h)
      ((measurable_frestrictLe₂ h).mono (le_universallyMeasurableSpace _) le_rfl)
  else
    @Nat.leRec a (fun b _ ↦
        {η : UMKernel (Π i : Finset.Iic a, X i) (Π i : Finset.Iic b, X i) // IsMarkovKernel η})
      ⟨@Kernel.deterministic _ _ (universallyMeasurableSpace inferInstance) inferInstance id
        (measurable_id'' (le_universallyMeasurableSpace _)), by infer_instance⟩
      (fun k _ η_k ↦
        haveI : IsMarkovKernel η_k.1 := η_k.2
        haveI : IsMarkovKernel (umStepKernel κ k) := isMarkovKernel_umStepKernel κ k
        ⟨UMKernel.umComp (umStepKernel κ k) η_k.1, inferInstance⟩)
      b (Nat.le_of_not_ge h) |>.1

/-- Markov property of `umPartialTraj κ a b`. -/
theorem isMarkovKernel_umPartialTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a b : ℕ) :
    IsMarkovKernel (umPartialTraj κ a b) := by
  unfold umPartialTraj
  split
  · infer_instance
  · exact Subtype.property _

/-- `IsMarkovKernel` instance for `umPartialTraj κ a b`. -/
instance instIsMarkovKernelUmPartialTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a b : ℕ) :
    IsMarkovKernel (umPartialTraj κ a b) :=
  isMarkovKernel_umPartialTraj κ a b

/-- Projectivity of finite-horizon laws of `umPartialTraj` (B&S Prop. 7.45). -/
theorem isProjectiveMeasureFamily_umPartialTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i) :
    IsProjectiveMeasureFamily
      (inducedFamily (fun b ↦ UMKernel.eval (umPartialTraj κ a b) x₀)) := by
  sorry

/-- Projective cylinder content induced by `umPartialTraj`. -/
def umTrajContent (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i) :
    AddContent ℝ≥0∞ (measurableCylinders X) :=
  projectiveFamilyContent (isProjectiveMeasureFamily_umPartialTraj κ x₀)

/-- σ-subadditivity of `umTrajContent` on measurable cylinders (B&S Prop. 7.45). -/
theorem isSigmaSubadditive_umTrajContent
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i) :
    (umTrajContent κ x₀).IsSigmaSubadditive := by
  sorry

/-- Carathéodory trajectory measure fiber on `Π n, X n`. -/
def umTrajFun (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) (x₀ : Π i : Finset.Iic a, X i) :
    Measure (Π n, X n) :=
  (umTrajContent κ x₀).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge (isSigmaSubadditive_umTrajContent κ x₀)

/-- Universal measurability of `umTrajFun κ a`. -/
theorem measurable_umTrajFun
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    @Measurable (Π i : Finset.Iic a, X i) (Measure (Π n, X n))
      (universallyMeasurableSpace inferInstance) _ (umTrajFun κ a) := by
  sorry

/-- Universally measurable Ionescu–Tulcea trajectory kernel (B&S Prop. 7.45). -/
def umTraj (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    UMKernel (Π i : Finset.Iic a, X i) (Π n, X n) :=
  @Kernel.mk (Π i : Finset.Iic a, X i) (Π n, X n)
    (universallyMeasurableSpace inferInstance) inferInstance
    (umTrajFun κ a) (measurable_umTrajFun κ a)

/-- Markov property of `umTraj κ a`. -/
theorem isMarkovKernel_umTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    IsMarkovKernel (umTraj κ a) := by
  sorry

/-- `IsMarkovKernel` instance for `umTraj κ a`. -/
instance instIsMarkovKernelUmTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    IsMarkovKernel (umTraj κ a) :=
  isMarkovKernel_umTraj κ a

/-- Trajectory probability law on `Π n, X n` (B&S Prop. 7.45). -/
def umTrajMeasure (μ₀ : ProbabilityMeasure (X 0))
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    Measure (Π n, X n) :=
  @Measure.bind (X 0) (Π n, X n) (universallyMeasurableSpace inferInstance) inferInstance
    (universalExtension (μ₀ : Measure (X 0)))
    (fun x₀ ↦ UMKernel.eval (umTraj κ 0)
      ((MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm x₀))

/-- Prefix marginal consistency of `umTraj` (B&S Prop. 7.45). -/
theorem umTraj_map_frestrictLe
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a b : ℕ) (x₀ : Π i : Finset.Iic a, X i) :
    (UMKernel.eval (umTraj κ a) x₀).map (frestrictLe b) =
      UMKernel.eval (umPartialTraj κ a b) x₀ := by
  sorry

/-- Uniqueness of `umTraj` from its prefix marginals (B&S Prop. 7.45). -/
theorem eq_umTraj (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ}
    (η : UMKernel (Π i : Finset.Iic a, X i) (Π n, X n))
    (hη : ∀ b x₀, (UMKernel.eval η x₀).map (frestrictLe b) =
      UMKernel.eval (umPartialTraj κ a b) x₀) :
    η = umTraj κ a := by
  sorry

/-- Probability-measure property of `umTrajMeasure μ₀ κ`. -/
theorem isProbabilityMeasure_umTrajMeasure (μ₀ : ProbabilityMeasure (X 0))
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    IsProbabilityMeasure (umTrajMeasure μ₀ κ) := by
  sorry

/-- Almost-everywhere Borel realization of `umTrajMeasure` (B&S Prop. 7.45, Lem. 7.28). -/
theorem exists_borel_trajMeasure_eq_universalTrajMeasure
    [∀ n, CountablyGenerated (X (n + 1))]
    (μ₀ : ProbabilityMeasure (X 0))
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    ∃ (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))),
      (∀ n, IsMarkovKernel (κ' n)) ∧
      ∀ (h : ∀ n, IsMarkovKernel (κ' n)),
        letI := h
        umTrajMeasure μ₀ κ = Kernel.trajMeasure (μ₀ : Measure (X 0)) κ' ∧
        ∀ n, (fun x ↦ UMKernel.eval (κ n) x) =ᵐ[(umTrajMeasure μ₀ κ).map (frestrictLe n)]
          (fun x ↦ κ' n x) := by
  sorry

end UMIonescuTulcea

end Layer2

/-! ## Layer 3: Lower and upper semianalytic functions -/

section Layer3

/-! ### §3.1 Lower and upper semianalytic functions and lattice-algebraic closure -/

/-- Lower semianalyticity: analyticity of strict real sublevel sets (B&S Def. 7.21). -/
def IsLowerSemianalytic {X : Type u} [TopologicalSpace X] (f : X → EReal) : Prop :=
  ∀ c : ℝ, AnalyticSet {x : X | f x < (c : EReal)}

/-- Upper semianalyticity: analyticity of strict real superlevel sets (B&S §7.7). -/
def IsUpperSemianalytic {X : Type u} [TopologicalSpace X] (f : X → EReal) : Prop :=
  ∀ c : ℝ, AnalyticSet {x : X | (c : EReal) < f x}

/-- Negation duality between `IsUpperSemianalytic` and `IsLowerSemianalytic`. -/
theorem isUpperSemianalytic_iff_isLowerSemianalytic_neg {X : Type u} [TopologicalSpace X]
    {f : X → EReal} :
    IsUpperSemianalytic f ↔ IsLowerSemianalytic (-f) := by
  constructor
  · intro hf c
    have heq : {x : X | (-f) x < (c : EReal)} = {x : X | ((-c : ℝ) : EReal) < f x} := by
      ext x
      simp only [mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg, EReal.neg_lt_comm]
    rw [heq]
    exact hf (-c)
  · intro hf c
    have heq : {x : X | (c : EReal) < f x} = {x : X | (-f) x < ((-c : ℝ) : EReal)} := by
      ext x
      simp only [mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg, EReal.lt_neg_comm, neg_neg]
    rw [heq]
    exact hf (-c)

/-- Non-strict sublevel characterization of `IsLowerSemianalytic` (B&S Lem. 7.30). -/
theorem isLowerSemianalytic_iff_forall_le {X : Type u} [TopologicalSpace X] [T2Space X]
    {f : X → EReal} :
    IsLowerSemianalytic f ↔ ∀ c : ℝ, AnalyticSet {x : X | f x ≤ (c : EReal)} := by
  sorry

/-- Strict epigraph characterization of `IsLowerSemianalytic`. -/
theorem isLowerSemianalytic_iff_analyticSet_epigraph {X : Type u}
    [TopologicalSpace X] {f : X → EReal} :
    IsLowerSemianalytic f ↔ AnalyticSet {p : X × ℝ | f p.1 < (p.2 : EReal)} := by
  sorry

/-- Analyticity of `A` iff `-1_A` is lower semianalytic. -/
theorem isLowerSemianalytic_neg_indicator_iff {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] {A : Set X} :
    IsLowerSemianalytic (fun x ↦ @ite _ (x ∈ A) (Classical.propDecidable _) (-1 : EReal) 0) ↔
      AnalyticSet A := by
  sorry

/-- Borel measurable functions into `EReal` are lower semianalytic. -/
theorem Measurable.isLowerSemianalytic {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EReal} (hf : Measurable f) :
    IsLowerSemianalytic f := fun c ↦ by
  have h : Set.univ ∩ (f ⁻¹' Set.Iio (c : EReal)) = {x | f x < (c : EReal)} := Set.univ_inter _
  rw [← h]
  exact IsSuslinTopSpace.analyticSet_univ.inter_measurableSet (hf measurableSet_Iio)

/-- Lower semicontinuous functions into `EReal` are lower semianalytic. -/
theorem LowerSemicontinuous.isLowerSemianalytic {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] {f : X → EReal} (hf : LowerSemicontinuous f) :
    IsLowerSemianalytic f := by
  borelize X
  exact Measurable.isLowerSemianalytic hf.measurable

/-- Simultaneously lower and upper semianalytic functions are measurable. -/
theorem measurable_of_isLowerSemianalytic_of_isUpperSemianalytic {X : Type u}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → EReal} (hl : IsLowerSemianalytic f) (hu : IsUpperSemianalytic f) :
    Measurable f := by
  sorry

/-- Borel equivalence for doubly semianalytic functions (B&S Lem. 7.30). -/
theorem isLowerSemianalytic_and_isUpperSemianalytic_iff_measurable {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EReal} :
    IsLowerSemianalytic f ∧ IsUpperSemianalytic f ↔ Measurable f := by
  sorry

/-- Analytic-σ-algebra measurability of lower semianalytic functions. -/
theorem IsLowerSemianalytic.measurable_analyticSigmaAlgebra {X : Type u}
    [TopologicalSpace X] {f : X → EReal} (hf : IsLowerSemianalytic f) :
    @Measurable X EReal (analyticSigmaAlgebra X) _ f := by
  sorry

/-- Universal measurability of lower semianalytic functions (B&S Lem. 7.30). -/
theorem IsLowerSemianalytic.universallyMeasurable {X : Type u}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → EReal} (hf : IsLowerSemianalytic f) :
    UniversallyMeasurable f :=
  hf.measurable_analyticSigmaAlgebra.mono
    (analyticSigmaAlgebra_le_universallyMeasurableSpace X) le_rfl

/-- Countable infimum closure of `IsLowerSemianalytic`. -/
theorem IsLowerSemianalytic.iInf {X : Type u} {ι : Sort v} [TopologicalSpace X]
    [Countable ι] {f : ι → X → EReal} (hf : ∀ i, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ⨅ i, f i x) := by
  sorry

/-- Nonempty countable supremum closure of `IsLowerSemianalytic`. -/
theorem IsLowerSemianalytic.iSup_of_nonempty {X : Type u} {ι : Sort v}
    [TopologicalSpace X] [T2Space X] [Nonempty ι] [Countable ι]
    {f : ι → X → EReal} (hf : ∀ i, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ⨆ i, f i x) := by
  sorry

/-- Countable supremum closure of `IsLowerSemianalytic`. -/
theorem IsLowerSemianalytic.iSup {X : Type u} {ι : Sort v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [Countable ι]
    {f : ι → X → EReal} (hf : ∀ i, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ⨆ i, f i x) := by
  sorry

/-- Closure of `IsLowerSemianalytic` under `EReal` addition. -/
theorem IsLowerSemianalytic.add {X : Type u} [TopologicalSpace X] [T2Space X]
    {f g : X → EReal} (hf : IsLowerSemianalytic f) (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (f + g) := by
  sorry

/-- Closure of `IsLowerSemianalytic` under `erealUpperAdd`. -/
theorem isLowerSemianalytic_erealUpperAdd {X : Type u} [TopologicalSpace X] [T2Space X]
    {f g : X → EReal} (hf : IsLowerSemianalytic f) (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (fun x ↦ erealUpperAdd (f x) (g x)) := by
  sorry

/-- Positive scaling closure of `IsLowerSemianalytic`. -/
theorem IsLowerSemianalytic.const_mul_of_pos {X : Type u} [TopologicalSpace X]
    {f : X → EReal} (hf : IsLowerSemianalytic f) {a : ℝ} (ha : 0 < a) :
    IsLowerSemianalytic (fun x ↦ (a : EReal) * f x) := by
  sorry

/-- Nonnegative scaling closure of `IsLowerSemianalytic`. -/
theorem IsLowerSemianalytic.const_mul_of_nonneg {X : Type u} [TopologicalSpace X]
    [IsSuslinTopSpace X] {f : X → EReal} (hf : IsLowerSemianalytic f) {a : ℝ} (ha : 0 ≤ a) :
    IsLowerSemianalytic (fun x ↦ (a : EReal) * f x) := by
  sorry

/-- Borel precomposition closure of `IsLowerSemianalytic` (B&S Lem. 7.30). -/
theorem IsLowerSemianalytic.comp_measurable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → EReal} (hf : IsLowerSemianalytic f) {g : X → Y} (hg : Measurable g) :
    IsLowerSemianalytic (f ∘ g) := by
  sorry

/-! ### §3.2 Partial infimum and supremum theorems over analytic domains -/

/-- Partial infimum `inf {f(x, y) | (x, y) ∈ D}`, equal to `⊤` on empty sections. -/
def partialInf {X : Type u} {Y : Type v} (D : Set (X × Y)) (f : X × Y → EReal) (x : X) : EReal :=
  ⨅ y : Y, ⨅ (_ : (x, y) ∈ D), f (x, y)

/-- Partial supremum `sup {f(x, y) | (x, y) ∈ D}`, equal to `⊥` on empty sections. -/
def partialSup {X : Type u} {Y : Type v} (D : Set (X × Y)) (f : X × Y → EReal) (x : X) : EReal :=
  ⨆ y : Y, ⨆ (_ : (x, y) ∈ D), f (x, y)

/-- Restricted-domain partial infimum theorem (B&S Prop. 7.47). -/
theorem isLowerSemianalytic_partialInf_of_inter {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set (X × Y)} {f : X × Y → EReal}
    (hf : ∀ c : ℝ, AnalyticSet (D ∩ {z : X × Y | f z < (c : EReal)})) :
    IsLowerSemianalytic (partialInf D f) := by
  sorry

/-- Partial infimum theorem over analytic domains (B&S Prop. 7.47). -/
theorem isLowerSemianalytic_partialInf {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic (partialInf D f) :=
  isLowerSemianalytic_partialInf_of_inter fun c ↦ hD.inter (hf c)

/-- Partial supremum theorem over analytic domains. -/
theorem isUpperSemianalytic_partialSup {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsUpperSemianalytic f) :
    IsUpperSemianalytic (partialSup D f) := by
  sorry

/-! ### §3.3 Analyticity of measure evaluation sets and the kernel integration theorem -/

/-- Analyticity of `{P | r < P A}` for analytic `A` (B&S Prop. 7.43; Kechris Thm. 29.26). -/
theorem AnalyticSet.analyticSet_setOf_probabilityMeasure_lt {Y : Type u}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (hA : AnalyticSet A) (r : ℝ≥0∞) :
    AnalyticSet {P : ProbabilityMeasure Y | r < (P : Measure Y) A} := by
  sorry

/-- Analyticity of `{P | r ≤ P A}` for analytic `A` (B&S Prop. 7.43). -/
theorem AnalyticSet.analyticSet_setOf_probabilityMeasure_le {Y : Type u}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (hA : AnalyticSet A) (r : ℝ≥0∞) :
    AnalyticSet {P : ProbabilityMeasure Y | r ≤ (P : Measure Y) A} := by
  sorry

/-- Parametric analyticity of `{(x, P) | r < P (A_x)}` for analytic `A` (B&S Props. 7.43, 7.48). -/
theorem AnalyticSet.analyticSet_setOf_fiber_probabilityMeasure_lt {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set (X × Y)} (hA : AnalyticSet A) (r : ℝ≥0∞) :
    AnalyticSet {p : X × ProbabilityMeasure Y |
      r < (p.2 : Measure Y) (Prod.mk p.1 ⁻¹' A)} := by
  sorry

/-- Upper semianalyticity of `(x, P) ↦ ((P (A_x) : ℝ≥0∞) : EReal)`. -/
theorem AnalyticSet.isUpperSemianalytic_probabilityMeasure_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set (X × Y)} (hA : AnalyticSet A) :
    IsUpperSemianalytic (fun p : X × ProbabilityMeasure Y ↦
      (((p.2 : Measure Y) (Prod.mk p.1 ⁻¹' A) : ℝ≥0∞) : EReal)) := by
  sorry

/-- Measure integration preserves lower semianalyticity (B&S Prop. 7.48). -/
theorem IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- Measure integration preserves upper semianalyticity (dual of B&S Prop. 7.48). -/
theorem IsUpperSemianalytic.erealIntegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsUpperSemianalytic f) :
    IsUpperSemianalytic (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- S-finite Borel kernel integration preserves lower semianalyticity (B&S Prop. 7.48). -/
theorem IsLowerSemianalytic.erealIntegral_kernel {X : Type u} {Y : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f)
    (q : Kernel X Y) [IsSFiniteKernel q] :
    IsLowerSemianalytic (fun x ↦ erealIntegral (q x) (fun y ↦ f (x, y))) := by
  sorry

/-- S-finite Borel kernel integration preserves upper semianalyticity (dual of B&S Prop. 7.48). -/
theorem IsUpperSemianalytic.erealIntegral_kernel {X : Type u} {Y : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsUpperSemianalytic f)
    (q : Kernel X Y) [IsSFiniteKernel q] :
    IsUpperSemianalytic (fun x ↦ erealIntegral (q x) (fun y ↦ f (x, y))) := by
  sorry

/-- S-finite Borel kernel `lintegral` preserves lower and upper semianalyticity. -/
theorem isLowerSemianalytic_and_isUpperSemianalytic_kernel_lintegral {X : Type u} {Y : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : Kernel X Y) [IsSFiniteKernel q] {f : X × Y → ℝ≥0∞} :
    (IsLowerSemianalytic (fun z ↦ (f z : EReal)) →
        IsLowerSemianalytic (fun x ↦ (∫⁻ y, f (x, y) ∂(q x) : EReal))) ∧
      (IsUpperSemianalytic (fun z ↦ (f z : EReal)) →
        IsUpperSemianalytic (fun x ↦ (∫⁻ y, f (x, y) ∂(q x) : EReal))) := by
  sorry

end Layer3

/-! ## Layer 4: Measurable selection theorems for optimization and stochastic control -/

section Layer4

/-! ### §4.1 Semianalytic `ε`-optimal and exact universally measurable selection and Bellman
operators -/

/-- Attainment locus `{x | ∃ y, (x, y) ∈ D ∧ f (x, y) = partialInf D f x}` (B&S Prop. 7.50). -/
def attainmentSet {X : Type u} {Y : Type v} (D : Set (X × Y)) (f : X × Y → EReal) : Set X :=
  {x : X | ∃ y : Y, (x, y) ∈ D ∧ f (x, y) = partialInf D f x}

/-- One-step discounted Bellman infimum operator (B&S Props. 7.47–7.48, §8.2). -/
def bellmanInf {X : Type u} {A : Type v} [MeasurableSpace X] [MeasurableSpace A]
    (D : Set (X × A)) (q : Kernel (X × A) X) (c : X × A → EReal) (α : ℝ)
    (J : X → EReal) (x : X) : EReal :=
  partialInf D (fun xa ↦ erealUpperAdd (c xa) ((α : EReal) * erealIntegral (q xa) J)) x

/-- Analytically measurable `ε`-optimal selection with `⊥`-fallback `b` (B&S Prop. 7.50). -/
theorem IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    ∃ g : X → Y, @Measurable X Y (analyticSigmaAlgebra X) _ g ∧
      ∀ x ∈ Prod.fst '' D, (x, g x) ∈ D ∧
        (partialInf D f x ≠ ⊥ → f (x, g x) ≤ partialInf D f x + (ε : EReal)) ∧
        (partialInf D f x = ⊥ → f (x, g x) ≤ (b x : EReal)) := by
  sorry

/-- Universal measurability of `attainmentSet D f` (B&S Prop. 7.50). -/
theorem IsLowerSemianalytic.universallyMeasurableSet_attainmentSet {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f) :
    UniversallyMeasurableSet (attainmentSet D f) := by
  sorry

/-- Exact universally measurable selector on `attainmentSet D f` (B&S Prop. 7.50). -/
theorem IsLowerSemianalytic.exists_universallyMeasurable_exact_on_attainmentSet
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    ∃ g : X → Y, UniversallyMeasurable g ∧
      (∀ x ∈ Prod.fst '' D, (x, g x) ∈ D) ∧
      (∀ x ∈ attainmentSet D f, f (x, g x) = partialInf D f x) ∧
      (∀ x ∈ Prod.fst '' D,
        (partialInf D f x ≠ ⊥ → f (x, g x) ≤ partialInf D f x + (ε : EReal)) ∧
        (partialInf D f x = ⊥ → f (x, g x) ≤ (b x : EReal))) := by
  sorry

/-- One-step Bellman preservation and universally measurable policy selection (B&S Props. 7.47–7.48,
7.50, §8.2). -/
theorem IsLowerSemianalytic.bellmanInf_and_exists_policy {X : Type u} {A : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [IsSuslinTopSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {D : Set (X × A)} (hD : AnalyticSet D)
    (q : Kernel (X × A) X) [IsSFiniteKernel q]
    {c : X × A → EReal} (hc : IsLowerSemianalytic c)
    {α : ℝ} (hα : 0 ≤ α)
    {J : X → EReal} (hJ : IsLowerSemianalytic J)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    IsLowerSemianalytic (bellmanInf D q c α J) ∧
      ∃ π : X → A, UniversallyMeasurable π ∧
        ∀ x ∈ Prod.fst '' D, (x, π x) ∈ D ∧
          ((∃ a, (x, a) ∈ D ∧
              erealUpperAdd (c (x, a)) ((α : EReal) * erealIntegral (q (x, a)) J) =
                bellmanInf D q c α J x) →
            erealUpperAdd (c (x, π x)) ((α : EReal) * erealIntegral (q (x, π x)) J) =
              bellmanInf D q c α J x) ∧
          (bellmanInf D q c α J x ≠ ⊥ →
            erealUpperAdd (c (x, π x)) ((α : EReal) * erealIntegral (q (x, π x)) J) ≤
              bellmanInf D q c α J x + (ε : EReal)) ∧
          (bellmanInf D q c α J x = ⊥ →
            erealUpperAdd (c (x, π x)) ((α : EReal) * erealIntegral (q (x, π x)) J) ≤
              (b x : EReal)) := by
  sorry

/-! ### §4.2 Exact and `ε`-optimal Borel selection under semicontinuity, inf-compactness, and
Carathéodory integrands -/

/-- `K`-inf-compactness: compact sublevel slices over compact `K ⊆ X` (FKZ13 Thms. 1.2, 3.1; B&S
Prop. 7.33). -/
def IsInfCompact {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set (X × Y)) (f : X × Y → EReal) : Prop :=
  ∀ (K : Set X), IsCompact K → ∀ c : ℝ,
    IsCompact {p : X × Y | p ∈ D ∧ p.1 ∈ K ∧ f p ≤ (c : EReal)}

/-- Exact measurable minimizer under `IsInfCompact` (FKZ13 Thms. 1.2, 3.1, 3.3). -/
theorem IsInfCompact.exists_measurable_minimizer {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [CompactlyGeneratedSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set (X × Y)} {f : X × Y → EReal} (hinf : IsInfCompact D f)
    (hlt : ∀ x, ∃ y, (x, y) ∈ D ∧ f (x, y) < ⊤) :
    LowerSemicontinuous (partialInf D f) ∧
      ∃ g : X → Y, Measurable g ∧ ∀ x, (x, g x) ∈ D ∧ f (x, g x) = partialInf D f x := by
  sorry

/-- Exact measurable minimizer for lower semicontinuous objective on compact `Y` (B&S Prop.
7.33). -/
theorem LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set (X × Y)} (hD : IsClosed D) (hne : ∀ x, ∃ y, (x, y) ∈ D)
    {f : X × Y → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (partialInf D f) ∧
      ∃ g : X → Y, Measurable g ∧ ∀ x, (x, g x) ∈ D ∧ f (x, g x) = partialInf D f x := by
  sorry

/-- `ε`-optimal measurable selection for upper semicontinuous objective on open `D` (B&S Lem.
7.21, Prop. 7.34). -/
theorem UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [MeasurableSpace Y]
    [Nonempty Y] {D : Set (X × Y)} (hD : IsOpen D)
    {f : X × Y → EReal} (hf : UpperSemicontinuous f)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    UpperSemicontinuous (partialInf D f) ∧
      ∃ g : X → Y, Measurable g ∧
        ∀ x ∈ Prod.fst '' D,
          (x, g x) ∈ D ∧
          (partialInf D f x ≠ ⊥ → f (x, g x) ≤ partialInf D f x + (ε : EReal)) ∧
          (partialInf D f x = ⊥ → f (x, g x) ≤ (b x : EReal)) := by
  sorry

/-- Measurable maximum theorem (Aliprantis–Border Thm. 18.19; Brown–Purves Thms. 1–2). -/
theorem exists_measurable_minimizer_of_caratheodory {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Γ : Ω → Set Y} (hcomp : ∀ ω, IsCompact (Γ ω)) (hne : ∀ ω, (Γ ω).Nonempty)
    (hΓ : ∀ U : Set Y, IsOpen U → MeasurableSet {ω : Ω | (Γ ω ∩ U).Nonempty})
    {f : Ω × Y → ℝ} (hf_cont : ∀ ω, Continuous (fun y ↦ f (ω, y)))
    (hf_meas : ∀ y, Measurable (fun ω ↦ f (ω, y))) :
    let m : Ω → ℝ := fun ω ↦ sInf ((fun y ↦ f (ω, y)) '' Γ ω)
    let M : Ω → Set Y := fun ω ↦ {y ∈ Γ ω | f (ω, y) = m ω}
    Measurable m ∧
      (∀ ω, IsCompact (M ω) ∧ (M ω).Nonempty) ∧
      (∀ U : Set Y, IsOpen U → MeasurableSet {ω : Ω | (M ω ∩ U).Nonempty}) ∧
      ∃ g : Ω → Y, Measurable g ∧ ∀ ω, g ω ∈ Γ ω ∧ f (ω, g ω) = m ω := by
  sorry

/-- Filippov's implicit function lemma (Aliprantis–Border Thm. 18.17; Castaing–Valadier Thm.
III.38). -/
theorem exists_measurable_of_caratheodory_eq {Ω : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace Ω]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z] [SeparableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Γ : Ω → Set Y} (hcomp : ∀ ω, IsCompact (Γ ω)) (hne : ∀ ω, (Γ ω).Nonempty)
    (hΓ : ∀ U : Set Y, IsOpen U → MeasurableSet {ω : Ω | (Γ ω ∩ U).Nonempty})
    {f : Ω × Y → Z} (hf_cont : ∀ ω, Continuous (fun y ↦ f (ω, y)))
    (hf_meas : ∀ y, Measurable (fun ω ↦ f (ω, y)))
    {h : Ω → Z} (hh : Measurable h) (hmem : ∀ ω, ∃ y ∈ Γ ω, f (ω, y) = h ω) :
    ∃ g : Ω → Y, Measurable g ∧ ∀ ω, g ω ∈ Γ ω ∧ f (ω, g ω) = h ω := by
  sorry

/-! ### §4.3 Universal Sainte-Beuve–Aumann measurable selection and Castaing representations -/

/-- Sainte-Beuve universal projection theorem (Sainte-Beuve Thm. 4; Cohn Prop. 8.4.4). -/
theorem MeasurableSet.universallyMeasurableSet_image_fst {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [AnalyticMeasurableSpace Y]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    UniversallyMeasurableSet (Prod.fst '' S) := by
  sorry

/-- Sainte-Beuve universal measurable selection theorem (Sainte-Beuve Thm. 3; Castaing–Valadier Thm.
III.22). -/
theorem MeasurableSet.exists_universallyMeasurable_mem {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [AnalyticMeasurableSpace Y] [Nonempty Y]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    ∃ g : Ω → Y, UniversallyMeasurable g ∧ ∀ ω ∈ Prod.fst '' S, (ω, g ω) ∈ S := by
  sorry

/-- Universal Castaing representation for closed-valued correspondences (Castaing–Valadier Thms.
III.9, III.22). -/
theorem exists_universallyMeasurable_castaing_representation {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {Γ : Ω → Set Y} (hclosed : ∀ ω, IsClosed (Γ ω)) (hne : ∀ ω, (Γ ω).Nonempty)
    (hgraph : MeasurableSet {p : Ω × Y | p.2 ∈ Γ p.1}) :
    ∃ φ : ℕ → Ω → Y, (∀ n, UniversallyMeasurable (φ n)) ∧
      (∀ n ω, φ n ω ∈ Γ ω) ∧ ∀ ω, closure (Set.range fun n ↦ φ n ω) = Γ ω := by
  sorry

/-- Castaing–Valadier weak-measurability, distance, and representation equivalence
(Castaing–Valadier Thm. III.30). -/
theorem weaklyMeasurable_iff_measurable_infDist_and_castaing {Ω : Type u} {Y : Type v}
    [mΩ : MeasurableSpace Ω] [PseudoMetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {Γ : Ω → Set Y} (hclosed : ∀ ω, IsClosed (Γ ω)) (hne : ∀ ω, (Γ ω).Nonempty) :
    ((∀ U : Set Y, IsOpen U → MeasurableSet {ω : Ω | (Γ ω ∩ U).Nonempty}) ↔
        ∀ y : Y, Measurable (fun ω ↦ Metric.infDist y (Γ ω))) ∧
      ((∀ U : Set Y, IsOpen U → MeasurableSet {ω : Ω | (Γ ω ∩ U).Nonempty}) ↔
        ∃ φ : ℕ → Ω → Y, (∀ n, Measurable (φ n)) ∧
          (∀ n ω, φ n ω ∈ Γ ω) ∧ ∀ ω, closure (Set.range fun n ↦ φ n ω) = Γ ω) ∧
      ((∀ U : Set Y, IsOpen U → MeasurableSet {ω : Ω | (Γ ω ∩ U).Nonempty}) →
        MeasurableSet {p : Ω × Y | p.2 ∈ Γ p.1}) ∧
      (MeasurableSet {p : Ω × Y | p.2 ∈ Γ p.1} →
        ∀ U : Set Y, IsOpen U → UniversallyMeasurableSet {ω : Ω | (Γ ω ∩ U).Nonempty}) := by
  sorry

/-- Aumann `μ`-a.e. measurable selection for s-finite `μ` (Cohn Thm. 8.5.3, Cor. 8.5.4;
Castaing–Valadier Thm. III.22). -/
theorem MeasurableSet.exists_measurable_ae_mem {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [AnalyticMeasurableSpace Y] [Nonempty Y]
    (μ : Measure Ω) [SFinite μ]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    ∃ g : Ω → Y, Measurable g ∧ ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' S → (ω, g ω) ∈ S := by
  sorry

/-- Exact measurable projection and selection on a complete s-finite measure space (Cohn Thm.
8.5.3, Cor. 8.5.4). -/
theorem MeasurableSet.exists_measurable_mem_of_isComplete {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [AnalyticMeasurableSpace Y] [Nonempty Y]
    (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    MeasurableSet (Prod.fst '' S) ∧
      ∃ g : Ω → Y, Measurable g ∧ ∀ ω ∈ Prod.fst '' S, (ω, g ω) ∈ S := by
  sorry

end Layer4

/-! ## Layer 5: Suslin probability-measure permanence and Blackwell spaces -/

section Layer5

/-! ### §5.1 Lusin and Suslin permanence of `ProbabilityMeasure` -/

/-- `IsLusinTopSpace` permanence for `ProbabilityMeasure X` (Bogachev II Thm. 8.9.6; cf. D&M A
III.60). -/
theorem isLusinTopSpace_probabilityMeasure (X : Type u)
    [TopologicalSpace X] [T35Space X] [IsLusinTopSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    IsLusinTopSpace (ProbabilityMeasure X) := by
  sorry

/-- `IsSuslinTopSpace` permanence for `ProbabilityMeasure X` (Bogachev II Thm. 8.9.6; cf. D&M A
III.60). -/
theorem isSuslinTopSpace_probabilityMeasure (X : Type u)
    [TopologicalSpace X] [T35Space X] [IsSuslinTopSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    IsSuslinTopSpace (ProbabilityMeasure X) := by
  sorry

/-! ### §5.2 Blackwell and strongly Blackwell spaces, atom determination, and the Borel graph
theorem -/

/-- Equality of `measurableAtom` partitions for two σ-algebras on `X` (Cohn §8.6). -/
def SameMeasurableAtoms {X : Type u} (m₁ m₂ : MeasurableSpace X) : Prop :=
  ∀ x : X, @measurableAtom X m₁ x = @measurableAtom X m₂ x

/-- Closure of `s` under `m`-measurable atoms. -/
def IsAtomSaturated {X : Type u} (m : MeasurableSpace X) (s : Set X) : Prop :=
  ∀ x : X, x ∈ s → @measurableAtom X m x ⊆ s

/-- Blackwell space: atom determination among countably generated sub-σ-algebras (Blackwell; Cohn
§8.6). -/
class IsBlackwellSpace (X : Type u) [m : MeasurableSpace X] : Prop where
  toCountablyGenerated : CountablyGenerated X
  eq_of_le_of_sameMeasurableAtoms :
    ∀ (m' : MeasurableSpace X), m' ≤ m → @CountablyGenerated X m' →
      SameMeasurableAtoms m' m → m' = m

/-- Strongly Blackwell space: atom-saturated sets lie in the sub-σ-algebra (Maitra; Bhaskara Rao–Rao
Ch. 2 §§8–11). -/
class IsStronglyBlackwellSpace (X : Type u) [m : MeasurableSpace X] : Prop where
  toCountablyGenerated : CountablyGenerated X
  measurableSet_of_isAtomSaturated :
    ∀ (m' : MeasurableSpace X), m' ≤ m → @CountablyGenerated X m' →
      ∀ s : Set X, MeasurableSet[m] s → IsAtomSaturated m' s → MeasurableSet[m'] s

attribute [instance 150] IsBlackwellSpace.toCountablyGenerated
attribute [instance 100] IsStronglyBlackwellSpace.toCountablyGenerated

/-- `IsBlackwellSpace` instance for `IsStronglyBlackwellSpace`. -/
instance IsStronglyBlackwellSpace.instIsBlackwellSpace {X : Type u}
    [m : MeasurableSpace X] [h : IsStronglyBlackwellSpace X] :
    IsBlackwellSpace X where
  toCountablyGenerated := h.toCountablyGenerated
  eq_of_le_of_sameMeasurableAtoms m' hm' hcg' hsame := by
    refine le_antisymm hm' fun s hs ↦
      h.measurableSet_of_isAtomSaturated m' hm' hcg' s hs fun x hx y hy ↦ ?_
    rw [hsame x] at hy
    exact @mem_of_mem_measurableAtom X m x y hy s hs hx

/-- Singleton measurable atoms in point-separating spaces. -/
theorem measurableAtom_eq_singleton_of_separatesPoints {X : Type u}
    [MeasurableSpace X] [SeparatesPoints X] (x : X) :
    measurableAtom x = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr (mem_measurableAtom_self x))
  rw [mem_singleton_iff]
  exact (separatesPoints_def fun s hs hxs ↦ mem_of_mem_measurableAtom hy hs hxs).symm

/-- Countable `m'`-measurable family separating distinct `m'`-atoms (Cohn §8.6). -/
theorem exists_countable_measurableSet_separating_atoms {X : Type u}
    (m' : MeasurableSpace X) [@CountablyGenerated X m'] :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, @MeasurableSet X m' s) ∧
      ∀ x y : X, @measurableAtom X m' x ≠ @measurableAtom X m' y →
        ∃ s ∈ C, x ∈ s ∧ y ∉ s := by
  sorry

/-- Two-sub-σ-algebra characterization of `IsStronglyBlackwellSpace` (Bhaskara Rao–Rao Ch. 2
§§8–11). -/
theorem isStronglyBlackwellSpace_iff_eq_of_sameMeasurableAtoms (X : Type u)
    [m : MeasurableSpace X] :
    IsStronglyBlackwellSpace X ↔
      CountablyGenerated X ∧
        ∀ (m₁ m₂ : MeasurableSpace X), m₁ ≤ m → m₂ ≤ m →
          @CountablyGenerated X m₁ → @CountablyGenerated X m₂ →
          SameMeasurableAtoms m₁ m₂ → m₁ = m₂ := by
  sorry

/-- Blackwell's sub-σ-algebra theorem for `AnalyticMeasurableSpace` (Blackwell Thm. 3; Cohn Thm.
8.6.7; D&M A III.26). -/
theorem isStronglyBlackwellSpace_of_analyticMeasurableSpace (X : Type u)
    [MeasurableSpace X] [AnalyticMeasurableSpace X] :
    IsStronglyBlackwellSpace X := by
  sorry

/-- `IsStronglyBlackwellSpace` instance for `AnalyticMeasurableSpace`. -/
instance AnalyticMeasurableSpace.instIsStronglyBlackwellSpace {X : Type u}
    [MeasurableSpace X] [AnalyticMeasurableSpace X] :
    IsStronglyBlackwellSpace X :=
  isStronglyBlackwellSpace_of_analyticMeasurableSpace X

/-- Mackey–Blackwell theorem on `AnalyticMeasurableSpace` (Blackwell Thm. 3; Cohn Thm. 8.6.7; D&M
A III.26). -/
theorem eq_of_countablyGenerated_separatesPoints {X : Type u}
    [m : MeasurableSpace X] [AnalyticMeasurableSpace X]
    (m₁ : MeasurableSpace X) (hm₁ : m₁ ≤ m)
    (hcg : @CountablyGenerated X m₁) (hsep : @SeparatesPoints X m₁) :
    m₁ = m := by
  sorry

/-- Measurable subsets preserve `IsBlackwellSpace`. -/
theorem IsBlackwellSpace.subtype_of_measurableSet {X : Type u}
    [MeasurableSpace X] [IsBlackwellSpace X] {A : Set X} (hA : MeasurableSet A) :
    IsBlackwellSpace A := by
  sorry

/-- Measurable subsets preserve `IsStronglyBlackwellSpace`. -/
theorem IsStronglyBlackwellSpace.subtype_of_measurableSet {X : Type u}
    [MeasurableSpace X] [IsStronglyBlackwellSpace X] {A : Set X} (hA : MeasurableSet A) :
    IsStronglyBlackwellSpace A := by
  sorry

/-- Countably generated surjective images preserve `IsStronglyBlackwellSpace` (Bhaskara Rao–Rao Ch.
2 §§8–11). -/
theorem IsStronglyBlackwellSpace.of_measurable_surjective {X : Type u} {Y : Type v}
    [MeasurableSpace X] [IsStronglyBlackwellSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y]
    {f : X → Y} (hf : Measurable f) (hsurj : Surjective f) :
    IsStronglyBlackwellSpace Y := by
  sorry

/-- Measurable bijections from Blackwell spaces are isomorphisms (Cohn §8.6; D&M A III.26). -/
theorem IsBlackwellSpace.isMeasurableEquiv_of_bijective {X : Type u} {Y : Type v}
    [MeasurableSpace X] [IsBlackwellSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y] [SeparatesPoints Y]
    {f : X → Y} (hf : Measurable f) (hbij : Bijective f) :
    ∃ e : X ≃ᵐ Y, ⇑e = f := by
  sorry

/-- Quotient measurable factorization from strongly Blackwell spaces (D&M A III.26 Rem. (b); Cohn
§8.6). -/
theorem IsStronglyBlackwellSpace.factorsThrough_measurable {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [IsStronglyBlackwellSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y] [SeparatesPoints Y]
    [MeasurableSpace Z]
    {p : X → Y} (hp : Measurable p) (hsurj : Surjective p)
    {h : Y → Z} (hcomp : Measurable (h ∘ p)) :
    Measurable h := by
  sorry

/-- Blackwell Borel graph theorem (Cohn §8.6; D&M A III.26). -/
theorem IsBlackwellSpace.measurable_of_isBlackwellSpace_graph {X : Type u} {Y : Type v}
    [MeasurableSpace X] [CountablyGenerated X] [SeparatesPoints X]
    [MeasurableSpace Y] {f : X → Y}
    (hG : IsBlackwellSpace {p : X × Y // p.2 = f p.1}) :
    Measurable f := by
  sorry

/-- Measurable graph theorem between `AnalyticMeasurableSpace`s (D&M A III.22; Cohn §8.6). -/
theorem AnalyticMeasurableSpace.measurableSet_graph_iff_measurable {X : Type u} {Y : Type v}
    [MeasurableSpace X] [AnalyticMeasurableSpace X]
    [MeasurableSpace Y] [AnalyticMeasurableSpace Y]
    {f : X → Y} :
    MeasurableSet {p : X × Y | p.2 = f p.1} ↔ Measurable f := by
  sorry

end Layer5

end TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection
