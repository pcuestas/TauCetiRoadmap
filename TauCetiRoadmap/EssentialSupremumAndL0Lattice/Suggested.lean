/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Function.EssSup.Basic
public import TauCeti.MeasureTheory.Function.L0.Basic
public import TauCeti.MeasureTheory.Function.L0.Complete
public import TauCeti.MeasureTheory.Function.L0.Convergence
public import TauCeti.MeasureTheory.Function.L0.Order
public import TauCeti.MeasureTheory.Function.Lp.Order
public import TauCeti.Order.ConditionallyCompleteLattice.Indexed
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.OptionalSampling
public import TauCeti.Probability.OptimalStopping.Optimality
public import TauCeti.Probability.OptimalStopping.SnellEnvelope
public import TauCeti.Probability.Process.StoppedValue
public import TauCeti.Probability.Process.Stopping

/-!
# Essential supremum, `L⁰` lattice completeness, and infinite-horizon Snell envelopes: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace TauCetiRoadmap.EssentialSupremumAndL0Lattice

/-! ## Layer 1: Essential supremum and infimum of arbitrary families -/

/-! ### §1.1 Existence, uniqueness, and countable realizing subfamilies -/

section Layer1_1

variable {α β ι : Type*} [MeasurableSpace α]

/-- Essential supremum predicate: `M` is the least `μ`-a.e. measurable upper bound of `X` (Neveu
Prop. VI-1-1; El Karoui App. A.1). -/
def IsEssSup [MeasurableSpace β] [Preorder β]
    (μ : Measure α) (X : ι → α → β) (M : α → β) : Prop :=
  AEMeasurable M μ ∧ (∀ i, X i ≤ᵐ[μ] M) ∧
    ∀ Z : α → β, AEMeasurable Z μ → (∀ i, X i ≤ᵐ[μ] Z) → M ≤ᵐ[μ] Z

/-- Essential infimum predicate: `M` is the greatest `μ`-a.e. measurable lower bound of `X` (Neveu
Prop. VI-1-1; El Karoui App. A.1). -/
def IsEssInf [MeasurableSpace β] [Preorder β]
    (μ : Measure α) (X : ι → α → β) (M : α → β) : Prop :=
  AEMeasurable M μ ∧ (∀ i, M ≤ᵐ[μ] X i) ∧
    ∀ Z : α → β, AEMeasurable Z μ → (∀ i, Z ≤ᵐ[μ] X i) → Z ≤ᵐ[μ] M

/-- Uniqueness of `IsEssSup` up to `μ`-a.e. equality. -/
theorem IsEssSup.ae_eq [MeasurableSpace β] [PartialOrder β] {μ : Measure α}
    {X : ι → α → β} {M₁ M₂ : α → β} (h₁ : IsEssSup μ X M₁) (h₂ : IsEssSup μ X M₂) :
    M₁ =ᵐ[μ] M₂ := by
  sorry

/-- Uniqueness of `IsEssInf` up to `μ`-a.e. equality. -/
theorem IsEssInf.ae_eq [MeasurableSpace β] [PartialOrder β] {μ : Measure α}
    {X : ι → α → β} {M₁ M₂ : α → β} (h₁ : IsEssInf μ X M₁) (h₂ : IsEssInf μ X M₂) :
    M₁ =ᵐ[μ] M₂ := by
  sorry

/-- `IsEssSup` is invariant under `μ`-a.e. equality of `X` and `M`. -/
theorem isEssSup_congr_ae [MeasurableSpace β] [Preorder β] {μ : Measure α}
    {X Y : ι → α → β} {M₁ M₂ : α → β} (hXY : ∀ i, X i =ᵐ[μ] Y i) (hM : M₁ =ᵐ[μ] M₂) :
    IsEssSup μ X M₁ ↔ IsEssSup μ Y M₂ := by
  sorry

/-- `IsEssInf` is invariant under `μ`-a.e. equality of `X` and `M`. -/
theorem isEssInf_congr_ae [MeasurableSpace β] [Preorder β] {μ : Measure α}
    {X Y : ι → α → β} {M₁ M₂ : α → β} (hXY : ∀ i, X i =ᵐ[μ] Y i) (hM : M₁ =ᵐ[μ] M₂) :
    IsEssInf μ X M₁ ↔ IsEssInf μ Y M₂ := by
  sorry

/-- Over an empty index type, `fun _ ↦ ⊥` is an essential supremum. -/
theorem isEssSup_empty [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [IsEmpty ι]
    (μ : Measure α) (X : ι → α → β) :
    IsEssSup μ X (fun _ ↦ ⊥) := by
  sorry

/-- Over an empty index type, `fun _ ↦ ⊤` is an essential infimum. -/
theorem isEssInf_empty [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [IsEmpty ι]
    (μ : Measure α) (X : ι → α → β) :
    IsEssInf μ X (fun _ ↦ ⊤) := by
  sorry

/-- Over a unique index, `X default` is an essential supremum. -/
theorem isEssSup_unique [MeasurableSpace β] [Preorder β] [Unique ι] {μ : Measure α}
    {X : ι → α → β} (hX : AEMeasurable (X default) μ) :
    IsEssSup μ X (X default) := by
  sorry

/-- For a countable family, pointwise `⨆` is an essential supremum. -/
theorem isEssSup_iSup_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] {μ : Measure α} {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssSup μ X (fun ω ↦ ⨆ i, X i ω) := by
  sorry

/-- For a countable family, pointwise `⨅` is an essential infimum. -/
theorem isEssInf_iInf_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] {μ : Measure α} {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssInf μ X (fun ω ↦ ⨅ i, X i ω) := by
  sorry

/-- For a nonempty countable bounded-above family, pointwise `⨆` is an essential supremum. -/
theorem isEssSup_ciSup_of_countable [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] [Nonempty ι] {μ : Measure α} {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) :
    IsEssSup μ X (fun ω ↦ ⨆ i, X i ω) := by
  sorry

/-- Countable superlevel cover for a measurable family on an s-finite space. -/
theorem exists_countable_superlevel_cover (μ : Measure α) [SFinite μ]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : ι → α → β) (hf : ∀ i, Measurable (f i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      ∀ (i : ι) (u : β), {ω | u < f i ω} ≤ᵐ[μ] ⋃ j ∈ J, {ω | u < f j ω} := by
  sorry

/-- Countable sublevel cover, dual to `exists_countable_superlevel_cover`. -/
theorem exists_countable_sublevel_cover (μ : Measure α) [SFinite μ]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : ι → α → β) (hf : ∀ i, Measurable (f i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      ∀ (i : ι) (u : β), {ω | f i ω < u} ≤ᵐ[μ] ⋃ j ∈ J, {ω | f j ω < u} := by
  sorry

/-- Existence and countable realization of `IsEssSup` in complete linear orders (Neveu Prop. VI-1-1;
El Karoui App. A.1). -/
theorem exists_countable_isEssSup [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω := by
  sorry

/-- Existence and countable realization of `IsEssInf` in complete linear orders (Neveu Prop. VI-1-1;
El Karoui App. A.1). -/
theorem exists_countable_isEssInf [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ Measurable M ∧ IsEssInf μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨅ j ∈ J, X j ω := by
  sorry

/-- Specialization of `exists_countable_isEssSup` to `ℝ≥0∞`. -/
theorem exists_countable_isEssSup_ennreal {μ : Measure α} [SFinite μ]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → ℝ≥0∞), J.Countable ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω :=
  exists_countable_isEssSup hX

/-- Specialization of `exists_countable_isEssSup` to `EReal`. -/
theorem exists_countable_isEssSup_ereal {μ : Measure α} [SFinite μ]
    {X : ι → α → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → EReal), J.Countable ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω :=
  exists_countable_isEssSup hX

/-- Existence and countable realization of `IsEssSup` for bounded-above families (Föllmer–Schied
Thm. A.37). -/
theorem exists_countable_isEssSup_of_bddAbove [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {μ : Measure α} [SFinite μ]
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ J.Nonempty ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ sSup ((fun j ↦ X j ω) '' J) := by
  sorry

/-- Existence and countable realization of `IsEssInf` for bounded-below families (Föllmer–Schied
Thm. A.37). -/
theorem exists_countable_isEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {μ : Measure α} [SFinite μ]
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ J.Nonempty ∧ Measurable M ∧ IsEssInf μ X M ∧
      M =ᵐ[μ] fun ω ↦ sInf ((fun j ↦ X j ω) '' J) := by
  sorry

/-- Specialization of `exists_countable_isEssSup_of_bddAbove` to `ℝ`. -/
theorem exists_countable_isEssSup_real [Nonempty ι] {μ : Measure α} [SFinite μ]
    {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    ∃ (J : Set ι) (M : α → ℝ), J.Countable ∧ J.Nonempty ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ sSup ((fun j ↦ X j ω) '' J) :=
  exists_countable_isEssSup_of_bddAbove hX hbdd

/-- An essential supremum lies `μ`-a.e. below any upper bound `Z` (measurable or not). -/
theorem IsEssSup.ae_le_of_forall_ae_le [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} {M : α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hM : IsEssSup μ X M)
    {Z : α → β} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    M ≤ᵐ[μ] Z := by
  sorry

/-- Real version of `IsEssSup.ae_le_of_forall_ae_le`. -/
theorem IsEssSup.ae_le_of_forall_ae_le_real [Nonempty ι] {μ : Measure α} [SFinite μ]
    {X : ι → α → ℝ} {M : α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hM : IsEssSup μ X M)
    {Z : α → ℝ} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    M ≤ᵐ[μ] Z := by
  sorry

end Layer1_1

/-! ### §1.2 Measurable representatives, sub-σ-algebra preservation, and scalar essSup comparison -/

section Layer1_2

variable {α β ι : Type*}

open scoped Classical in
/-- Measurable representative of `f`: preserves `Measurable f`, else `h.mk f`, else `sSup ∅`. -/
def measurableRepSup [MeasurableSpace α] [MeasurableSpace β] [SupSet β]
    (μ : Measure α) (f : α → β) : α → β :=
  if Measurable f then f
  else if h : AEMeasurable f μ then h.mk f
  else fun _ ↦ sSup ∅

open scoped Classical in
/-- Measurable representative of `f`, dual to `measurableRepSup`. -/
def measurableRepInf [MeasurableSpace α] [MeasurableSpace β] [InfSet β]
    (μ : Measure α) (f : α → β) : α → β :=
  if Measurable f then f
  else if h : AEMeasurable f μ then h.mk f
  else fun _ ↦ sInf ∅

/-- `measurableRepSup μ f` is measurable. -/
theorem measurable_measurableRepSup [MeasurableSpace α] [MeasurableSpace β] [SupSet β]
    (μ : Measure α) (f : α → β) : Measurable (measurableRepSup μ f) := by
  classical
  unfold measurableRepSup
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂.measurable_mk
  · exact measurable_const

/-- `measurableRepInf μ f` is measurable. -/
theorem measurable_measurableRepInf [MeasurableSpace α] [MeasurableSpace β] [InfSet β]
    (μ : Measure α) (f : α → β) : Measurable (measurableRepInf μ f) := by
  classical
  unfold measurableRepInf
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂.measurable_mk
  · exact measurable_const

open scoped Classical in
/-- Canonical measurable indexed essential supremum `iEssSup μ X` (Neveu Prop. VI-1-1;
Föllmer–Schied Thm. A.37). -/
def iEssSup [MeasurableSpace α] [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) : α → β :=
  if hμ : SFinite μ then
    let f : ι → α → β := fun i ↦ measurableRepSup μ (X i)
    let hf : ∀ i, Measurable (f i) := fun i ↦ measurable_measurableRepSup μ (X i)
    let J : Set ι := (@exists_countable_superlevel_cover α β ι _ μ hμ _ _ _ _ _ _ f hf).choose
    fun ω ↦ sSup ((fun j ↦ f j ω) '' J)
  else fun _ ↦ sSup ∅

open scoped Classical in
/-- Canonical measurable indexed essential infimum `iEssInf μ X`, dual to `iEssSup`. -/
def iEssInf [MeasurableSpace α] [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) : α → β :=
  if hμ : SFinite μ then
    let f : ι → α → β := fun i ↦ measurableRepInf μ (X i)
    let hf : ∀ i, Measurable (f i) := fun i ↦ measurable_measurableRepInf μ (X i)
    let J : Set ι := (@exists_countable_sublevel_cover α β ι _ μ hμ _ _ _ _ _ _ f hf).choose
    fun ω ↦ sInf ((fun j ↦ f j ω) '' J)
  else fun _ ↦ sInf ∅

variable {m : MeasurableSpace α} [m0 : MeasurableSpace α]

/-- `iEssSup μ X` is Borel measurable. -/
@[fun_prop]
theorem measurable_iEssSup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (X : ι → α → β) : Measurable (iEssSup μ X) := by
  sorry

/-- `iEssInf μ X` is Borel measurable. -/
@[fun_prop]
theorem measurable_iEssInf [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (X : ι → α → β) : Measurable (iEssInf μ X) := by
  sorry

/-- `iEssSup μ X` is strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_iEssSup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) :
    StronglyMeasurable (iEssSup μ X) :=
  (measurable_iEssSup μ X).stronglyMeasurable

/-- `iEssInf μ X` is strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_iEssInf [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) :
    StronglyMeasurable (iEssInf μ X) :=
  (measurable_iEssInf μ X).stronglyMeasurable

/-- `iEssSup μ X` preserves `Measurable[m]` for `m ≤ m0`. -/
theorem measurable_iEssSup_of_le [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) (μ : Measure α) {X : ι → α → β}
    (hX : ∀ i, Measurable[m] (X i)) :
    Measurable[m] (iEssSup μ X) := by
  sorry

/-- `iEssSup μ X` preserves `StronglyMeasurable[m]` for `m ≤ m0`. -/
theorem stronglyMeasurable_iEssSup_of_le [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (hm : m ≤ m0) (μ : Measure α)
    {X : ι → α → β} (hX : ∀ i, StronglyMeasurable[m] (X i)) :
    StronglyMeasurable[m] (iEssSup μ X) := by
  have h : Measurable[m] (iEssSup μ X) :=
    measurable_iEssSup_of_le hm μ fun i ↦ (hX i).measurable
  let _ := m
  exact h.stronglyMeasurable

/-- `iEssInf μ X` preserves `Measurable[m]` for `m ≤ m0`. -/
theorem measurable_iEssInf_of_le [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) (μ : Measure α) {X : ι → α → β}
    (hX : ∀ i, Measurable[m] (X i)) :
    Measurable[m] (iEssInf μ X) := by
  sorry

/-- `iEssSup μ X` satisfies `IsEssSup μ X` (Neveu Prop. VI-1-1). -/
theorem isEssSup_iEssSup [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssSup μ X (iEssSup μ X) := by
  sorry

/-- `iEssInf μ X` satisfies `IsEssInf μ X` (Neveu Prop. VI-1-1). -/
theorem isEssInf_iEssInf [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssInf μ X (iEssInf μ X) := by
  sorry

/-- Each `X i` lies `μ`-a.e. below `iEssSup μ X`. -/
theorem le_iEssSup_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) (i : ι) :
    X i ≤ᵐ[μ] iEssSup μ X :=
  (isEssSup_iEssSup hX).2.1 i

/-- `iEssSup μ X` lies `μ`-a.e. below any upper bound `Z`. -/
theorem iEssSup_ae_le [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    {Z : α → β} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    iEssSup μ X ≤ᵐ[μ] Z :=
  (isEssSup_iEssSup hX).ae_le_of_forall_ae_le hX hZ

/-- `iEssInf μ X` lies `μ`-a.e. below each `X i`. -/
theorem iEssInf_le_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) (i : ι) :
    iEssInf μ X ≤ᵐ[μ] X i :=
  (isEssInf_iEssInf hX).2.1 i

/-- Any lower bound `Z` lies `μ`-a.e. below `iEssInf μ X`. -/
theorem ae_le_iEssInf [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    {Z : α → β} (hZ : ∀ i, Z ≤ᵐ[μ] X i) :
    Z ≤ᵐ[μ] iEssInf μ X := by
  sorry

/-- `iEssSup μ X` satisfies `IsEssSup μ X` for bounded-above families (Föllmer–Schied Thm. A.37). -/
theorem isEssSup_iEssSup_of_bddAbove [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) :
    IsEssSup μ X (iEssSup μ X) := by
  sorry

/-- `iEssInf μ X` satisfies `IsEssInf μ X` for bounded-below families (Föllmer–Schied Thm. A.37). -/
theorem isEssInf_iEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i) :
    IsEssInf μ X (iEssInf μ X) := by
  sorry

/-- Each `X i` lies `μ`-a.e. below `iEssSup μ X` for bounded-above families. -/
theorem le_iEssSup_ae_of_bddAbove [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) (i : ι) :
    X i ≤ᵐ[μ] iEssSup μ X :=
  (isEssSup_iEssSup_of_bddAbove hX hbdd).2.1 i

/-- `iEssSup μ X` lies `μ`-a.e. below any upper bound `Z` (conditionally complete). -/
theorem iEssSup_ae_le_of_bddAbove [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) {Z : α → β} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    iEssSup μ X ≤ᵐ[μ] Z := by
  sorry

/-- `iEssInf μ X` lies `μ`-a.e. below each `X i` for bounded-below families. -/
theorem iEssInf_le_ae_of_bddBelow [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i) (i : ι) :
    iEssInf μ X ≤ᵐ[μ] X i :=
  (isEssInf_iEssInf_of_bddBelow hX hbdd).2.1 i

/-- Any lower bound `Z` lies `μ`-a.e. below `iEssInf μ X` (conditionally complete). -/
theorem ae_le_iEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) {Z : α → β} (hZ : ∀ i, Z ≤ᵐ[μ] X i) :
    Z ≤ᵐ[μ] iEssInf μ X := by
  sorry

/-- Congruence of `iEssSup` under `μ`-a.e. equality. -/
theorem iEssSup_congr_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X Y : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    iEssSup μ X =ᵐ[μ] iEssSup μ Y := by
  sorry

/-- Monotonicity of `iEssSup` under `≤ᵐ[μ]`. -/
theorem iEssSup_mono_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X Y : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    iEssSup μ X ≤ᵐ[μ] iEssSup μ Y := by
  sorry

/-- Reindexing invariance of `iEssSup` along an equivalence. -/
theorem Equiv.iEssSup_comp {κ : Type*} [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] (e : κ ≃ ι) {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun k ↦ X (e k)) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- Compatibility of `iEssSup` with `μ.restrict s`. -/
theorem iEssSup_restrict_ae_eq [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] (s : Set α) {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup (μ.restrict s) X =ᵐ[μ.restrict s] iEssSup μ X := by
  sorry

/-- Invariance of `iEssSup` under `ν ≪ μ`. -/
theorem iEssSup_ae_eq_of_absolutelyContinuous [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ ν : Measure α} [SFinite μ] [SFinite ν] (hνμ : ν ≪ μ)
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup ν X =ᵐ[ν] iEssSup μ X := by
  sorry

/-- On countable index types, `iEssSup μ X =ᵐ[μ] ⨆ i, X i`. -/
theorem iEssSup_ae_eq_iSup [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] [Countable ι]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ X =ᵐ[μ] fun ω ↦ ⨆ i, X i ω := by
  sorry

/-- Over a nonempty `Finset`, `iEssSup` agrees `μ`-a.e. with `Finset.sup'`. -/
theorem iEssSup_finset_ae_eq_sup' [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {s : Finset ι} (hs : s.Nonempty) {X : ι → α → β}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    haveI : Nonempty s := hs.to_subtype
    iEssSup μ (fun i : s ↦ X i.1) =ᵐ[μ] fun ω ↦ s.sup' hs (fun i ↦ X i ω) := by
  sorry

/-- Over `Bool`, `iEssSup` agrees `μ`-a.e. with `f ⊔ g`. -/
theorem iEssSup_bool_ae_eq_sup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {f g : α → β}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    iEssSup μ (fun b : Bool ↦ cond b f g) =ᵐ[μ] f ⊔ g := by
  sorry

/-- Interchange of family `iEssSup` with scalar `essSup`. -/
theorem essSup_iEssSup_eq_iSup_essSup [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    essSup (iEssSup μ X) μ = ⨆ i, essSup (X i) μ := by
  sorry

/-- Interchange of family `iEssInf` with scalar `essInf`. -/
theorem essInf_iEssInf_eq_iInf_essInf [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    essInf (iEssInf μ X) μ = ⨅ i, essInf (X i) μ := by
  sorry

end Layer1_2

/-! ### §1.3 Algebraic, order-isomorphism, and casting laws -/

section Layer1_3

variable {α β γ ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Order isomorphisms commute `μ`-a.e. with `iEssSup` (Föllmer–Schied App. A.5). -/
theorem OrderIso.comp_iEssSup_ae_eq [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [CompleteLinearOrder γ] [TopologicalSpace γ] [OrderTopology γ] [SecondCountableTopology γ]
    [MeasurableSpace γ] [BorelSpace γ] (φ : β ≃o γ) {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    (fun ω ↦ φ (iEssSup μ X ω)) =ᵐ[μ] iEssSup μ (fun i ω ↦ φ (X i ω)) := by
  sorry

/-- Negation swaps `iEssSup` and `iEssInf` on `EReal`. -/
theorem iEssSup_neg_ereal {X : ι → α → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun i ω ↦ -X i ω) =ᵐ[μ] fun ω ↦ -iEssInf μ X ω := by
  sorry

/-- Negation swaps `iEssSup` and `iEssInf` on bounded-below `ℝ` families. -/
theorem iEssSup_neg_real [Nonempty ι] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) :
    iEssSup μ (fun i ω ↦ -X i ω) =ᵐ[μ] fun ω ↦ -iEssInf μ X ω := by
  sorry

/-- Translation law for `iEssSup` on `ℝ` (Föllmer–Schied App. A.5). -/
theorem iEssSup_add_const_real [Nonempty ι] {X : ι → α → ℝ} {Z : α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (fun i ↦ X i + Z) =ᵐ[μ] iEssSup μ X + Z := by
  sorry

/-- Subadditivity of `iEssSup` on `ℝ` (Föllmer–Schied App. A.5). -/
theorem iEssSup_add_le_real [Nonempty ι] {X Y : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hbddX : ∃ U : α → ℝ, ∀ i, X i ≤ᵐ[μ] U) (hbddY : ∃ V : α → ℝ, ∀ i, Y i ≤ᵐ[μ] V) :
    iEssSup μ (fun i ↦ X i + Y i) ≤ᵐ[μ] iEssSup μ X + iEssSup μ Y := by
  sorry

/-- Nonnegative scaling commutes with `iEssSup` on `ℝ`. -/
theorem iEssSup_const_smul_of_nonneg [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (fun i ↦ c • X i) =ᵐ[μ] c • iEssSup μ X := by
  sorry

/-- Nonpositive scaling turns `iEssSup` into `iEssInf` on `ℝ`. -/
theorem iEssSup_const_smul_of_nonpos [Nonempty ι] {c : ℝ} (hc : c ≤ 0) {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) :
    iEssSup μ (fun i ↦ c • X i) =ᵐ[μ] c • iEssInf μ X := by
  sorry

/-- Translation law for `iEssSup` on `ℝ≥0∞`. -/
theorem iEssSup_add_const_ennreal [Nonempty ι] {X : ι → α → ℝ≥0∞} {Z : α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ) :
    iEssSup μ (fun i ↦ X i + Z) =ᵐ[μ] iEssSup μ X + Z := by
  sorry

/-- Constant multiplication commutes with `iEssSup` on `ℝ≥0∞`. -/
theorem iEssSup_const_mul_ennreal (c : ℝ≥0∞) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun i ω ↦ c * X i ω) =ᵐ[μ] fun ω ↦ c * iEssSup μ X ω := by
  sorry

/-- Finite constant multiplication commutes with `iEssInf` on `ℝ≥0∞`. -/
theorem iEssInf_const_mul_ennreal [Nonempty ι] {c : ℝ≥0∞} (hc : c ≠ ∞) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssInf μ (fun i ω ↦ c * X i ω) =ᵐ[μ] fun ω ↦ c * iEssInf μ X ω := by
  sorry

/-- `ENNReal.ofReal` commutes `μ`-a.e. with `iEssSup`. -/
theorem ofReal_iEssSup_ae_eq [Nonempty ι] {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    (fun ω ↦ ENNReal.ofReal (iEssSup μ X ω)) =ᵐ[μ]
      iEssSup μ (fun i ω ↦ ENNReal.ofReal (X i ω)) := by
  sorry

/-- Coercion `ℝ → EReal` commutes `μ`-a.e. with `iEssSup`. -/
theorem coe_ereal_iEssSup_ae_eq [Nonempty ι] {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    (fun ω ↦ ((iEssSup μ X ω : ℝ) : EReal)) =ᵐ[μ] iEssSup μ (fun i ω ↦ (X i ω : EReal)) := by
  sorry

/-- `ENNReal.toReal` commutes `μ`-a.e. with `iEssSup` under an a.e. finite bound. -/
theorem toReal_iEssSup_ennreal_ae_eq [Nonempty ι] {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ≥0∞, (∀ᵐ ω ∂μ, Y ω ≠ ∞) ∧ ∀ i, X i ≤ᵐ[μ] Y) :
    (fun ω ↦ (iEssSup μ X ω).toReal) =ᵐ[μ] iEssSup μ (fun i ω ↦ (X i ω).toReal) := by
  sorry

end Layer1_3

/-! ## Layer 2: Complete and conditionally complete lattice structures on `L⁰` and `Lᵖ` -/

/-! ### §2.1 Complete lattices on `AEEqFun` and `TauCeti.L0`, and the measure Boolean algebra -/

section Layer2_1

variable {α β ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Scoped `CompleteLattice (α →ₘ[μ] β)` extending `AEEqFun.instLattice` (Fremlin 241G). -/
scoped instance instCompleteLatticeAEEqFun [SFinite μ]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] :
    CompleteLattice (α →ₘ[μ] β) :=
  { AEEqFun.instLattice with
    sSup s := AEEqFun.mk (iEssSup μ (fun f : s ↦ (f.1 : α → β)))
      (stronglyMeasurable_iEssSup μ _).aestronglyMeasurable
    isLUB_sSup s :=
      ⟨fun f hf ↦ by
        rw [← AEEqFun.coeFn_le]
        exact (le_iEssSup_ae (fun g : s ↦ g.1.aemeasurable) ⟨f, hf⟩).trans_eq
          (AEEqFun.coeFn_mk _ _).symm,
       fun g hg ↦ by
        rw [← AEEqFun.coeFn_le]
        exact (AEEqFun.coeFn_mk _ _).trans_le
          (iEssSup_ae_le (fun f : s ↦ f.1.aemeasurable)
            fun f ↦ (AEEqFun.coeFn_le).mpr (hg f.2))⟩
    sInf s := AEEqFun.mk (iEssInf μ (fun f : s ↦ (f.1 : α → β)))
      (stronglyMeasurable_iEssInf μ _).aestronglyMeasurable
    isGLB_sInf s :=
      ⟨fun f hf ↦ by
        rw [← AEEqFun.coeFn_le]
        exact (AEEqFun.coeFn_mk _ _).trans_le
          (iEssInf_le_ae (fun g : s ↦ g.1.aemeasurable) ⟨f, hf⟩),
       fun g hg ↦ by
        rw [← AEEqFun.coeFn_le]
        exact (ae_le_iEssInf (fun f : s ↦ f.1.aemeasurable)
          fun f ↦ (AEEqFun.coeFn_le).mpr (hg f.2)).trans_eq (AEEqFun.coeFn_mk _ _).symm⟩
    top := AEEqFun.const α ⊤
    le_top f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_const α (⊤ : β) (μ := μ)] with ω hω
      rw [hω]
      exact le_top
    bot := AEEqFun.const α ⊥
    bot_le f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_const α (⊥ : β) (μ := μ)] with ω hω
      rw [hω]
      exact bot_le }

/-- Transfer `CompleteLattice` along an `OrderIso`, extending `[Lattice L]`. -/
@[instance_reducible]
def completeLatticeOfOrderIso {L M : Type*} [instL : Lattice L] [CompleteLattice M]
    (e : L ≃o M) : CompleteLattice L :=
  { instL with
    sSup s := e.symm (sSup (e '' s))
    isLUB_sSup _ :=
      ⟨fun f hf ↦ (e.le_symm_apply).mpr (le_sSup ⟨f, hf, rfl⟩),
       fun _ hg ↦ (e.symm_apply_le).mpr (sSup_le fun _ ⟨_, hf, hEq⟩ ↦ hEq ▸ e.monotone (hg hf))⟩
    sInf s := e.symm (sInf (e '' s))
    isGLB_sInf _ :=
      ⟨fun f hf ↦ (e.symm_apply_le).mpr (sInf_le ⟨f, hf, rfl⟩),
       fun _ hg ↦ (e.le_symm_apply).mpr (le_sInf fun _ ⟨_, hf, hEq⟩ ↦ hEq ▸ e.monotone (hg hf))⟩
    top := e.symm ⊤
    le_top _ := (e.le_symm_apply).mpr le_top
    bot := e.symm ⊥
    bot_le _ := (e.symm_apply_le).mpr bot_le }

/-- Order isomorphism `TauCeti.L0 E μ ≃o (α →ₘ[μ] E)`. -/
def orderIsoL0AEEqFun {E : Type*} [TopologicalSpace E] [Preorder E] :
    TauCeti.L0 E μ ≃o (α →ₘ[μ] E) where
  toEquiv := TauCeti.L0.equivAEEqFun
  map_rel_iff' := by
    intro f g
    simp only [TauCeti.L0.equivAEEqFun_apply, ← TauCeti.L0.le_def]

/-- Scoped `CompleteLattice (TauCeti.L0 β μ)` extending `TauCeti.L0.instLattice` (Fremlin 241G). -/
scoped instance instCompleteLatticeL0 [SFinite μ]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] :
    CompleteLattice (TauCeti.L0 β μ) :=
  completeLatticeOfOrderIso (orderIsoL0AEEqFun (E := β) (μ := μ))

/-- Representative of `⨆ i, f i` in `α →ₘ[μ] β` matches `iEssSup`. -/
theorem coeFn_iSup_aeEqFun [SFinite μ]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : ι → α →ₘ[μ] β) :
    ⇑(⨆ i, f i) =ᵐ[μ] iEssSup μ (fun i ↦ (f i : α → β)) := by
  sorry

/-- Countable supremum property on `α →ₘ[μ] β` (Fremlin 241G). -/
theorem exists_countable_sSup_eq_biSup_aeEqFun [SFinite μ]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (s : Set (α →ₘ[μ] β)) :
    ∃ t ⊆ s, t.Countable ∧ sSup s = ⨆ f ∈ t, f := by
  sorry

/-- Frame and coframe distributivity (`CompleteDistribLattice` laws) on `α →ₘ[μ] β` (Meyer-Nieberg
§1.1). -/
theorem inf_sSup_and_sup_sInf_aeEqFun [SFinite μ]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : α →ₘ[μ] β) (s : Set (α →ₘ[μ] β)) :
    f ⊓ sSup s = ⨆ g ∈ s, f ⊓ g ∧ f ⊔ sInf s = ⨅ g ∈ s, f ⊔ g := by
  sorry

/-- `TauCeti.L0.toAEEqFun` preserves `iSup`. -/
theorem toAEEqFun_iSup_l0 [SFinite μ]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : ι → TauCeti.L0 β μ) :
    (⨆ i, f i).toAEEqFun = ⨆ i, (f i).toAEEqFun := by
  sorry

/-- Supremum of unit indicators of null-measurable sets matches `iEssSup`. -/
theorem coeFn_iSup_indicator_one [SFinite μ] {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) μ) :
    ⇑(⨆ i, AEEqFun.mk ((A i).indicator (1 : α → ℝ≥0∞))
        (aestronglyMeasurable_const.indicator₀ (hA i))) =ᵐ[μ]
      iEssSup μ (fun i ↦ (A i).indicator (1 : α → ℝ≥0∞)) := by
  sorry

open scoped Classical in
/-- Scoped `CompleteBooleanAlgebra (α →ₘ[μ] Bool)` (measure algebra of `μ`; Fremlin 322A). -/
scoped instance instCompleteBooleanAlgebraAEEqFunBool [SFinite μ] :
    CompleteBooleanAlgebra (α →ₘ[μ] Bool) :=
  { AEEqFun.instPartialOrder with
    sup f g := AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f g
    le_sup_left f g := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f g] with ω hω
      rw [hω]
      exact le_sup_left
    le_sup_right f g := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f g] with ω hω
      rw [hω]
      exact le_sup_right
    sup_le f g h hf hg := by
      rw [← AEEqFun.coeFn_le] at hf hg ⊢
      filter_upwards [hf, hg, AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f g] with
        ω hfw hgw hω
      rw [hω]
      exact sup_le hfw hgw
    inf f g := AEEqFun.comp₂ (· ⊓ ·) continuous_of_discreteTopology f g
    inf_le_left f g := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology f g] with ω hω
      rw [hω]
      exact inf_le_left
    inf_le_right f g := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology f g] with ω hω
      rw [hω]
      exact inf_le_right
    le_inf f g h hg hh := by
      rw [← AEEqFun.coeFn_le] at hg hh ⊢
      filter_upwards [hg, hh, AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology g h] with
        ω hgw hhw hω
      rw [hω]
      exact le_inf hgw hhw
    le_sup_inf f g h := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards
        [AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology
          (AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f g)
          (AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f h),
         AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f g,
         AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f h,
         AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f
          (AEEqFun.comp₂ (· ⊓ ·) continuous_of_discreteTopology g h),
         AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology g h] with
        ω h1 h2 h3 h4 h5
      change ⇑(AEEqFun.comp₂ (· ⊓ ·) continuous_of_discreteTopology
          (AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f g)
          (AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f h)) ω ≤
        ⇑(AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f
          (AEEqFun.comp₂ (· ⊓ ·) continuous_of_discreteTopology g h)) ω
      rw [h1, h2, h3, h4, h5]
      exact le_sup_inf
    compl f := AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f
    sdiff f g := AEEqFun.comp₂ (· \ ·) continuous_of_discreteTopology f g
    himp f g := AEEqFun.comp₂ (· ⇨ ·) continuous_of_discreteTopology f g
    top := AEEqFun.const α true
    bot := AEEqFun.const α false
    le_top f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_const α true (μ := μ)] with ω hω
      rw [hω]
      exact le_top
    bot_le f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_const α false (μ := μ)] with ω hω
      rw [hω]
      exact bot_le
    inf_compl_le_bot f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards
        [AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology f
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f),
         AEEqFun.coeFn_comp (·ᶜ) continuous_of_discreteTopology f,
         AEEqFun.coeFn_const α false (μ := μ)] with ω h1 h2 h3
      change ⇑(AEEqFun.comp₂ (· ⊓ ·) continuous_of_discreteTopology f
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f)) ω ≤
        ⇑(AEEqFun.const α false (μ := μ)) ω
      rw [h1, h2, h3]
      exact inf_compl_eq_bot.le
    top_le_sup_compl f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards
        [AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology f
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f),
         AEEqFun.coeFn_comp (·ᶜ) continuous_of_discreteTopology f,
         AEEqFun.coeFn_const α true (μ := μ)] with ω h1 h2 h3
      change ⇑(AEEqFun.const α true (μ := μ)) ω ≤
        ⇑(AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology f
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f)) ω
      rw [h1, h2, h3]
      exact sup_compl_eq_top.ge
    sdiff_eq f g := by
      apply AEEqFun.ext
      filter_upwards
        [AEEqFun.coeFn_comp₂ (· \ ·) continuous_of_discreteTopology f g,
         AEEqFun.coeFn_comp₂ (· ⊓ ·) continuous_of_discreteTopology f
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology g),
         AEEqFun.coeFn_comp (·ᶜ) continuous_of_discreteTopology g] with ω h1 h2 h3
      change ⇑(AEEqFun.comp₂ (· \ ·) continuous_of_discreteTopology f g) ω =
        ⇑(AEEqFun.comp₂ (· ⊓ ·) continuous_of_discreteTopology f
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology g)) ω
      rw [h1, h2, h3]
      exact sdiff_eq
    himp_eq f g := by
      apply AEEqFun.ext
      filter_upwards
        [AEEqFun.coeFn_comp₂ (· ⇨ ·) continuous_of_discreteTopology f g,
         AEEqFun.coeFn_comp₂ (· ⊔ ·) continuous_of_discreteTopology g
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f),
         AEEqFun.coeFn_comp (·ᶜ) continuous_of_discreteTopology f] with ω h1 h2 h3
      change ⇑(AEEqFun.comp₂ (· ⇨ ·) continuous_of_discreteTopology f g) ω =
        ⇑(AEEqFun.comp₂ (· ⊔ ·) continuous_of_discreteTopology g
          (AEEqFun.comp (·ᶜ) continuous_of_discreteTopology f)) ω
      rw [h1, h2, h3]
      exact himp_eq
    sSup s :=
      let g : s → α → ℝ≥0∞ := fun f ω ↦ cond (f.1 ω) 1 0
      AEEqFun.mk (fun ω ↦ if 0 < iEssSup μ g ω then true else false)
        ((Measurable.ite (measurableSet_lt measurable_const (measurable_iEssSup μ g))
          measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable)
    isLUB_sSup s := by
      let g : s → α → ℝ≥0∞ := fun f ω ↦ cond (f.1 ω) 1 0
      have hg : ∀ f : s, AEMeasurable (g f) μ := fun f ↦
        (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (1 : ℝ≥0∞) 0)).measurable.comp_aemeasurable
          f.1.aemeasurable
      refine ⟨fun f hf ↦ ?_, fun u hu ↦ ?_⟩
      · rw [← AEEqFun.coeFn_le]
        filter_upwards [le_iEssSup_ae hg ⟨f, hf⟩,
          AEEqFun.coeFn_mk (fun ω ↦ if 0 < iEssSup μ g ω then true else false)
            ((Measurable.ite (measurableSet_lt measurable_const (measurable_iEssSup μ g))
              measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable)] with
          ω hle hmk
        rw [hmk]
        cases hfw : f ω
        · exact bot_le
        · have hpos : 0 < iEssSup μ g ω := by
            have : (1 : ℝ≥0∞) ≤ iEssSup μ g ω := by simpa [g, hfw] using hle
            exact zero_lt_one.trans_le this
          simp [hpos]
      · rw [← AEEqFun.coeFn_le]
        have hle_u : ∀ f : s, g f ≤ᵐ[μ] fun ω ↦ cond (u ω) 1 0 := fun f ↦ by
          filter_upwards [(AEEqFun.coeFn_le).mpr (hu f.2)] with ω hle
          cases hfw : f.1 ω <;> cases huw : u ω <;> simp [g, hfw, huw] at hle ⊢
          exact absurd hle (by decide)
        filter_upwards [iEssSup_ae_le hg hle_u,
          AEEqFun.coeFn_mk (fun ω ↦ if 0 < iEssSup μ g ω then true else false)
            ((Measurable.ite (measurableSet_lt measurable_const (measurable_iEssSup μ g))
              measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable)] with
          ω hle hmk
        rw [hmk]
        cases huw : u ω
        · have hnot : ¬ (0 < iEssSup μ g ω) := by
            have h0 : iEssSup μ g ω ≤ 0 := by simpa [huw] using hle
            exact not_lt.mpr h0
          simp [hnot]
        · exact le_top
    sInf s :=
      let g : s → α → ℝ≥0∞ := fun f ω ↦ cond (f.1 ω) 1 0
      AEEqFun.mk (fun ω ↦ if 0 < iEssInf μ g ω then true else false)
        ((Measurable.ite (measurableSet_lt measurable_const (measurable_iEssInf μ g))
          measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable)
    isGLB_sInf s := by
      let g : s → α → ℝ≥0∞ := fun f ω ↦ cond (f.1 ω) 1 0
      have hg : ∀ f : s, AEMeasurable (g f) μ := fun f ↦
        (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (1 : ℝ≥0∞) 0)).measurable.comp_aemeasurable
          f.1.aemeasurable
      refine ⟨fun f hf ↦ ?_, fun l hl ↦ ?_⟩
      · rw [← AEEqFun.coeFn_le]
        filter_upwards [iEssInf_le_ae hg ⟨f, hf⟩,
          AEEqFun.coeFn_mk (fun ω ↦ if 0 < iEssInf μ g ω then true else false)
            ((Measurable.ite (measurableSet_lt measurable_const (measurable_iEssInf μ g))
              measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable)] with
          ω hle hmk
        rw [hmk]
        cases hfw : f ω
        · have hnot : ¬ (0 < iEssInf μ g ω) := by
            have h0 : iEssInf μ g ω ≤ 0 := by simpa [g, hfw] using hle
            exact not_lt.mpr h0
          simp [hnot]
        · exact le_top
      · rw [← AEEqFun.coeFn_le]
        have hle_l : ∀ f : s, (fun ω ↦ cond (l ω) 1 0) ≤ᵐ[μ] g f := fun f ↦ by
          filter_upwards [(AEEqFun.coeFn_le).mpr (hl f.2)] with ω hle
          cases hlw : l ω <;> cases hfw : f.1 ω <;> simp [g, hlw, hfw] at hle ⊢
          exact absurd hle (by decide)
        filter_upwards [ae_le_iEssInf hg hle_l,
          AEEqFun.coeFn_mk (fun ω ↦ if 0 < iEssInf μ g ω then true else false)
            ((Measurable.ite (measurableSet_lt measurable_const (measurable_iEssInf μ g))
              measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable)] with
          ω hle hmk
        rw [hmk]
        cases hlw : l ω
        · exact bot_le
        · have hpos : 0 < iEssInf μ g ω := by
            have : (1 : ℝ≥0∞) ≤ iEssInf μ g ω := by simpa [hlw] using hle
            exact zero_lt_one.trans_le this
          simp [hpos] }

open scoped Classical in
/-- Indicator map from null-measurable sets into `α →ₘ[μ] Bool` (Fremlin 322A). -/
def toMeasureAlgebra (μ : Measure α) (s : {s : Set α // NullMeasurableSet s μ}) : α →ₘ[μ] Bool :=
  have hmeas : Measurable (fun ω ↦ if ω ∈ toMeasurable μ s.1 then true else false) :=
    Measurable.ite (measurableSet_toMeasurable μ s.1) measurable_const measurable_const
  have hae : (fun ω ↦ if ω ∈ toMeasurable μ s.1 then true else false) =ᵐ[μ]
      fun ω ↦ if ω ∈ s.1 then true else false := by
    filter_upwards [s.2.toMeasurable_ae_eq] with ω hω
    have hiff : ω ∈ toMeasurable μ s.1 ↔ ω ∈ s.1 := by simpa using hω
    simp [hiff]
  AEEqFun.mk (fun ω ↦ if ω ∈ s.1 then true else false)
    (hmeas.aemeasurable.congr hae).aestronglyMeasurable

/-- `toMeasureAlgebra` preserves and reflects `≤ᵐ[μ]`. -/
theorem toMeasureAlgebra_le_iff (μ : Measure α)
    (s t : {s : Set α // NullMeasurableSet s μ}) :
    toMeasureAlgebra μ s ≤ toMeasureAlgebra μ t ↔ (s.1 : Set α) ≤ᵐ[μ] t.1 := by
  sorry

/-- Surjectivity of `toMeasureAlgebra` onto `α →ₘ[μ] Bool`. -/
theorem exists_toMeasureAlgebra_eq (μ : Measure α) (f : α →ₘ[μ] Bool) :
    ∃ s : {s : Set α // NullMeasurableSet s μ}, toMeasureAlgebra μ s = f := by
  sorry

end Layer2_1

/-! ### §2.2 Conditionally complete lattices on `AEEqFun` and `TauCeti.L0`, and metric convergence -/

section Layer2_2

variable {α β ι : Type*} [MeasurableSpace α] {μ : Measure α}

open scoped Classical in
/-- Polymorphic `ConditionallyCompleteLattice (α →ₘ[μ] β)` builder extending `AEEqFun.instLattice`
(Fremlin 241G). -/
@[instance_reducible]
def conditionallyCompleteLatticeAEEqFun [SFinite μ]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] :
    ConditionallyCompleteLattice (α →ₘ[μ] β) :=
  { AEEqFun.instLattice with
    sSup s :=
      if s.Nonempty ∧ BddAbove s then
        AEEqFun.mk (iEssSup μ (fun f : s ↦ (f.1 : α → β)))
          (stronglyMeasurable_iEssSup μ _).aestronglyMeasurable
      else AEEqFun.const α (sSup ∅)
    sInf s :=
      if s.Nonempty ∧ BddBelow s then
        AEEqFun.mk (iEssInf μ (fun f : s ↦ (f.1 : α → β)))
          (stronglyMeasurable_iEssInf μ _).aestronglyMeasurable
      else AEEqFun.const α (sInf ∅)
    isLUB_csSup s hne hbdd := by
      have hcond : s.Nonempty ∧ BddAbove s := ⟨hne, hbdd⟩
      have : Nonempty s := hne.to_subtype
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : ∃ Y : α → β, ∀ f : s, (f.1 : α → β) ≤ᵐ[μ] Y :=
        ⟨g, fun f ↦ (AEEqFun.coeFn_le).mpr (hg f.2)⟩
      refine ⟨fun f hf ↦ ?_, fun u hu ↦ ?_⟩
      · rw [ite_eq_left hcond, ← AEEqFun.coeFn_le]
        exact (le_iEssSup_ae_of_bddAbove (fun k : s ↦ k.1.aemeasurable) hbdd' ⟨f, hf⟩).trans_eq
          (AEEqFun.coeFn_mk _ _).symm
      · rw [ite_eq_left hcond, ← AEEqFun.coeFn_le]
        exact (AEEqFun.coeFn_mk _ _).trans_le
          (iEssSup_ae_le_of_bddAbove (fun k : s ↦ k.1.aemeasurable)
            fun k ↦ (AEEqFun.coeFn_le).mpr (hu k.2))
    isGLB_csInf s hne hbdd := by
      have hcond : s.Nonempty ∧ BddBelow s := ⟨hne, hbdd⟩
      have : Nonempty s := hne.to_subtype
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : ∃ Y : α → β, ∀ f : s, Y ≤ᵐ[μ] (f.1 : α → β) :=
        ⟨g, fun f ↦ (AEEqFun.coeFn_le).mpr (hg f.2)⟩
      refine ⟨fun f hf ↦ ?_, fun l hl ↦ ?_⟩
      · rw [ite_eq_left hcond, ← AEEqFun.coeFn_le]
        exact (AEEqFun.coeFn_mk _ _).trans_le
          (iEssInf_le_ae_of_bddBelow (fun k : s ↦ k.1.aemeasurable) hbdd' ⟨f, hf⟩)
      · rw [ite_eq_left hcond, ← AEEqFun.coeFn_le]
        exact (ae_le_iEssInf_of_bddBelow (fun k : s ↦ k.1.aemeasurable)
          fun k ↦ (AEEqFun.coeFn_le).mpr (hl k.2)).trans_eq (AEEqFun.coeFn_mk _ _).symm }

/-- Transfer `ConditionallyCompleteLattice` along an `OrderIso`, extending `[Lattice L]`. -/
@[instance_reducible]
def conditionallyCompleteLatticeOfOrderIso {L M : Type*} [instL : Lattice L]
    [ConditionallyCompleteLattice M] (e : L ≃o M) : ConditionallyCompleteLattice L :=
  { instL with
    sSup s := e.symm (sSup (e '' s))
    sInf s := e.symm (sInf (e '' s))
    isLUB_csSup s hne hbdd := by
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : BddAbove (e '' s) :=
        ⟨e g, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ e.monotone (hg hf)⟩
      have hlub := isLUB_csSup (hne.image e) hbdd'
      exact ⟨fun f hf ↦ (e.le_symm_apply).mpr (hlub.1 ⟨f, hf, rfl⟩),
        fun u hu ↦ (e.symm_apply_le).mpr (hlub.2 fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ e.monotone (hu hf))⟩
    isGLB_csInf s hne hbdd := by
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : BddBelow (e '' s) :=
        ⟨e g, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ e.monotone (hg hf)⟩
      have hglb := isGLB_csInf (hne.image e) hbdd'
      exact ⟨fun f hf ↦ (e.symm_apply_le).mpr (hglb.1 ⟨f, hf, rfl⟩),
        fun l hl ↦ (e.le_symm_apply).mpr (hglb.2 fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ e.monotone (hl hf))⟩ }

/-- Polymorphic `ConditionallyCompleteLattice (TauCeti.L0 β μ)` builder. -/
@[instance_reducible]
def conditionallyCompleteLatticeL0 [SFinite μ]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] :
    ConditionallyCompleteLattice (TauCeti.L0 β μ) :=
  @conditionallyCompleteLatticeOfOrderIso _ _ TauCeti.L0.instLattice
    (conditionallyCompleteLatticeAEEqFun (μ := μ) (β := β)) (orderIsoL0AEEqFun (E := β) (μ := μ))

/-- Scoped `ConditionallyCompleteLattice (α →ₘ[μ] ℝ)` (Fremlin 241G; Meyer-Nieberg Lem. 2.6.1). -/
scoped instance instConditionallyCompleteLatticeAEEqFunReal [SFinite μ] :
    ConditionallyCompleteLattice (α →ₘ[μ] ℝ) :=
  conditionallyCompleteLatticeAEEqFun

/-- Scoped `ConditionallyCompleteLattice (α →ₘ[μ] ℝ≥0)`. -/
scoped instance instConditionallyCompleteLatticeAEEqFunNNReal [SFinite μ] :
    ConditionallyCompleteLattice (α →ₘ[μ] ℝ≥0) :=
  conditionallyCompleteLatticeAEEqFun

/-- Scoped `ConditionallyCompleteLattice (TauCeti.L0 ℝ μ)`. -/
scoped instance instConditionallyCompleteLatticeL0Real [SFinite μ] :
    ConditionallyCompleteLattice (TauCeti.L0 ℝ μ) :=
  conditionallyCompleteLatticeL0

/-- Scoped `ConditionallyCompleteLattice (TauCeti.L0 ℝ≥0 μ)`. -/
scoped instance instConditionallyCompleteLatticeL0NNReal [SFinite μ] :
    ConditionallyCompleteLattice (TauCeti.L0 ℝ≥0 μ) :=
  conditionallyCompleteLatticeL0

/-- `BddAbove` in `α →ₘ[μ] ℝ` iff representatives share a `μ`-a.e. real upper bound. -/
theorem bddAbove_aeEqFun_real_iff [SFinite μ] {s : Set (α →ₘ[μ] ℝ)} :
    BddAbove s ↔ ∃ Y : α → ℝ, ∀ f ∈ s, (f : α → ℝ) ≤ᵐ[μ] Y := by
  sorry

/-- Representative of `sSup s` in `α →ₘ[μ] ℝ` matches `iEssSup`. -/
theorem coeFn_sSup_aeEqFun_real [SFinite μ] {s : Set (α →ₘ[μ] ℝ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ⇑(sSup s) =ᵐ[μ] iEssSup μ (fun f : s ↦ (f.1 : α → ℝ)) := by
  sorry

/-- Representative of `sSup s` in `α →ₘ[μ] ℝ≥0` matches `iEssSup`. -/
theorem coeFn_sSup_aeEqFun_nnreal [SFinite μ] {s : Set (α →ₘ[μ] ℝ≥0)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ⇑(sSup s) =ᵐ[μ] iEssSup μ (fun f : s ↦ (f.1 : α → ℝ≥0)) := by
  sorry

/-- `sSup ∅ = 0` in `α →ₘ[μ] ℝ`. -/
@[simp]
theorem csSup_empty_aeEqFun_real [SFinite μ] : sSup (∅ : Set (α →ₘ[μ] ℝ)) = 0 := by
  sorry

/-- `sSup s = 0` for unbounded-above `s` in `α →ₘ[μ] ℝ`. -/
theorem csSup_of_not_bddAbove_aeEqFun_real [SFinite μ] {s : Set (α →ₘ[μ] ℝ)}
    (h : ¬BddAbove s) : sSup s = 0 := by
  sorry

/-- Countable supremum property on `α →ₘ[μ] ℝ` (Fremlin 241G). -/
theorem exists_countable_sSup_eq_aeEqFun_real [SFinite μ] {s : Set (α →ₘ[μ] ℝ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ t ⊆ s, t.Countable ∧ t.Nonempty ∧ sSup s = sSup t := by
  sorry

/-- `TauCeti.L0.toAEEqFun` preserves `sSup` on `TauCeti.L0 ℝ μ`. -/
theorem toAEEqFun_sSup_l0_real [SFinite μ] {s : Set (TauCeti.L0 ℝ μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    (sSup s).toAEEqFun = sSup (TauCeti.L0.toAEEqFun '' s) := by
  sorry

/-- `TauCeti.L0.toAEEqFun` preserves `sSup` on `TauCeti.L0 ℝ≥0 μ`. -/
theorem toAEEqFun_sSup_l0_nnreal [SFinite μ] {s : Set (TauCeti.L0 ℝ≥0 μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    (sSup s).toAEEqFun = sSup (TauCeti.L0.toAEEqFun '' s) := by
  sorry

/-- Monotone bounded-above sequences converge in the `L⁰` metric to `⨆ n, f n`. -/
theorem tendsto_l0_iSup_of_monotone [IsFiniteMeasure μ] {f : ℕ → TauCeti.L0 ℝ μ}
    (hmono : Monotone f) (hbdd : BddAbove (Set.range f)) :
    Tendsto f atTop (𝓝 (⨆ n, f n)) := by
  sorry

end Layer2_2

/-! ### §2.3 Order-completeness and Banach-lattice properties of `Lp ℝ p μ` (`0 ≤ p ≤ ∞`) -/

section Layer2_3

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

open scoped Classical in
/-- Scoped `ConditionallyCompleteLattice (Lp ℝ p μ)` on `[SFinite μ]` (Meyer-Nieberg Lem. 2.6.1;
Fremlin 243H). -/
scoped instance instConditionallyCompleteLatticeLpReal [SFinite μ] {p : ℝ≥0∞} :
    ConditionallyCompleteLattice (Lp ℝ p μ) :=
  { Lp.instLattice with
    sSup s :=
      if h : s.Nonempty ∧ BddAbove s then
        let M : α →ₘ[μ] ℝ := sSup (Subtype.val '' s)
        let f₀ : Lp ℝ p μ := h.1.choose
        let hf₀ : f₀ ∈ s := h.1.choose_spec
        let g : Lp ℝ p μ := h.2.choose
        let hg : g ∈ upperBounds s := h.2.choose_spec
        have hbdd : BddAbove (Subtype.val '' s) :=
          ⟨g.1, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hg hf)⟩
        have hle₁ : (f₀ : α → ℝ) ≤ᵐ[μ] (M : α → ℝ) :=
          (AEEqFun.coeFn_le).mpr (le_csSup hbdd ⟨f₀, hf₀, rfl⟩)
        have hle₂ : (M : α → ℝ) ≤ᵐ[μ] (g : α → ℝ) :=
          (AEEqFun.coeFn_le).mpr (csSup_le (h.1.image Subtype.val)
            fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hg hf))
        have hmem : MemLp M p μ :=
          MemLp.mono' ((Lp.memLp f₀).norm.add (Lp.memLp g).norm) M.aestronglyMeasurable
            ((hle₁.and hle₂).mono fun x ⟨hx₁, hx₂⟩ ↦ by
              simp only [Pi.add_apply, Real.norm_eq_abs]
              rcases le_or_gt 0 (M x) with hMx | hMx
              · rw [abs_of_nonneg hMx]
                exact (hx₂.trans (le_abs_self (g x))).trans
                  (le_add_of_nonneg_left (abs_nonneg (f₀ x)))
              · rw [abs_of_neg hMx]
                exact ((neg_le_neg hx₁).trans (neg_le_abs (f₀ x))).trans
                  (le_add_of_nonneg_right (abs_nonneg (g x))))
        ⟨M, (Lp.mem_Lp_iff_memLp.mpr hmem)⟩
      else 0
    sInf s :=
      if h : s.Nonempty ∧ BddBelow s then
        let M : α →ₘ[μ] ℝ := sInf (Subtype.val '' s)
        let f₀ : Lp ℝ p μ := h.1.choose
        let hf₀ : f₀ ∈ s := h.1.choose_spec
        let g : Lp ℝ p μ := h.2.choose
        let hg : g ∈ lowerBounds s := h.2.choose_spec
        have hbdd : BddBelow (Subtype.val '' s) :=
          ⟨g.1, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hg hf)⟩
        have hle₁ : (g : α → ℝ) ≤ᵐ[μ] (M : α → ℝ) :=
          (AEEqFun.coeFn_le).mpr (le_csInf (h.1.image Subtype.val)
            fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hg hf))
        have hle₂ : (M : α → ℝ) ≤ᵐ[μ] (f₀ : α → ℝ) :=
          (AEEqFun.coeFn_le).mpr (csInf_le hbdd ⟨f₀, hf₀, rfl⟩)
        have hmem : MemLp M p μ :=
          MemLp.mono' ((Lp.memLp g).norm.add (Lp.memLp f₀).norm) M.aestronglyMeasurable
            ((hle₁.and hle₂).mono fun x ⟨hx₁, hx₂⟩ ↦ by
              simp only [Pi.add_apply, Real.norm_eq_abs]
              rcases le_or_gt 0 (M x) with hMx | hMx
              · rw [abs_of_nonneg hMx]
                exact (hx₂.trans (le_abs_self (f₀ x))).trans
                  (le_add_of_nonneg_left (abs_nonneg (g x)))
              · rw [abs_of_neg hMx]
                exact ((neg_le_neg hx₁).trans (neg_le_abs (g x))).trans
                  (le_add_of_nonneg_right (abs_nonneg (f₀ x))))
        ⟨M, (Lp.mem_Lp_iff_memLp.mpr hmem)⟩
      else 0
    isLUB_csSup s hne hbdd := by
      have hcond : s.Nonempty ∧ BddAbove s := ⟨hne, hbdd⟩
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : BddAbove (Subtype.val '' s) :=
        ⟨g.1, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hg hf)⟩
      have hlub := isLUB_csSup (hne.image Subtype.val) hbdd'
      refine ⟨fun f hf ↦ ?_, fun u hu ↦ ?_⟩
      · rw [← Subtype.coe_le_coe]
        simp only [hcond, and_self, ↓reduceDIte]
        exact hlub.1 ⟨f, hf, rfl⟩
      · rw [← Subtype.coe_le_coe]
        simp only [hcond, and_self, ↓reduceDIte]
        exact hlub.2 fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hu hf)
    isGLB_csInf s hne hbdd := by
      have hcond : s.Nonempty ∧ BddBelow s := ⟨hne, hbdd⟩
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : BddBelow (Subtype.val '' s) :=
        ⟨g.1, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hg hf)⟩
      have hglb := isGLB_csInf (hne.image Subtype.val) hbdd'
      refine ⟨fun f hf ↦ ?_, fun l hl ↦ ?_⟩
      · rw [← Subtype.coe_le_coe]
        simp only [hcond, and_self, ↓reduceDIte]
        exact hglb.1 ⟨f, hf, rfl⟩
      · rw [← Subtype.coe_le_coe]
        simp only [hcond, and_self, ↓reduceDIte]
        exact hglb.2 fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ Subtype.coe_le_coe.mpr (hl hf) }

open scoped Classical in
/-- Arbitrary-measure `ConditionallyCompleteLattice (Lp ℝ p μ)` builder for `0 < p < ∞` (Fremlin
243H). -/
@[instance_reducible]
def conditionallyCompleteLatticeLpRealOfPosNeTop {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ∞) :
    ConditionallyCompleteLattice (Lp ℝ p μ) :=
  { Lp.instLattice with
    sSup s :=
      if h : s.Nonempty ∧ BddAbove s then
        let f₀ : Lp ℝ p μ := h.1.choose
        let hf₀ : f₀ ∈ s := h.1.choose_spec
        let g : Lp ℝ p μ := h.2.choose
        let hg : g ∈ upperBounds s := h.2.choose_spec
        let h₀ := ((Lp.memLp f₀).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
        let h₁ := ((Lp.memLp g).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
        let t₀ : Set α := h₀.choose
        let ht₀ : MeasurableSet t₀ := h₀.choose_spec.1
        let hf₀0 : (f₀ : α → ℝ) =ᵐ[μ.restrict t₀ᶜ] 0 := h₀.choose_spec.2.1
        letI : SigmaFinite (μ.restrict t₀) := h₀.choose_spec.2.2
        let t₁ : Set α := h₁.choose
        let ht₁ : MeasurableSet t₁ := h₁.choose_spec.1
        let hg0 : (g : α → ℝ) =ᵐ[μ.restrict t₁ᶜ] 0 := h₁.choose_spec.2.1
        letI : SigmaFinite (μ.restrict t₁) := h₁.choose_spec.2.2
        let t : Set α := t₀ ∪ t₁
        have ht : MeasurableSet t := ht₀.union ht₁
        haveI : SigmaFinite (μ.restrict t) := inferInstance
        haveI : Nonempty s := h.1.to_subtype
        let M_fun : α → ℝ := t.indicator (iEssSup (μ.restrict t) (fun f : s ↦ (f.1 : α → ℝ)))
        have hM_meas : StronglyMeasurable M_fun := (stronglyMeasurable_iEssSup _ _).indicator ht
        have hbdd_t : ∃ Y : α → ℝ, ∀ f : s, (f.1 : α → ℝ) ≤ᵐ[μ.restrict t] Y :=
          ⟨g, fun f ↦ ae_restrict_of_ae ((Lp.coeFn_le f.1 g).mpr (hg f.2))⟩
        have hle₁_t : (f₀ : α → ℝ) ≤ᵐ[μ.restrict t] M_fun := by
          filter_upwards
            [le_iEssSup_ae_of_bddAbove (fun f : s ↦ (Lp.aestronglyMeasurable f.1).aemeasurable.restrict) hbdd_t ⟨f₀, hf₀⟩,
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        have hle₁_tc : (f₀ : α → ℝ) ≤ᵐ[μ.restrict tᶜ] M_fun := by
          have hf₀_tc : (f₀ : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_left) le_rfl)
              hf₀0
          filter_upwards [hf₀_tc, ae_restrict_mem ht.compl] with x hx hxtc
          have hnt : x ∉ t := hxtc
          simp [M_fun, hnt, hx]
        have hle₁ : (f₀ : α → ℝ) ≤ᵐ[μ] M_fun :=
          ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge
            (ae_add_measure_iff.mpr ⟨hle₁_t, hle₁_tc⟩)
        have hle₂_t : M_fun ≤ᵐ[μ.restrict t] (g : α → ℝ) := by
          filter_upwards
            [iEssSup_ae_le_of_bddAbove (fun f : s ↦ (Lp.aestronglyMeasurable f.1).aemeasurable.restrict)
              (fun f : s ↦ ae_restrict_of_ae ((Lp.coeFn_le f.1 g).mpr (hg f.2))),
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        have hle₂_tc : M_fun ≤ᵐ[μ.restrict tᶜ] (g : α → ℝ) := by
          have hg_tc : (g : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_right) le_rfl)
              hg0
          filter_upwards [hg_tc, ae_restrict_mem ht.compl] with x hx hxtc
          have hnt : x ∉ t := hxtc
          simp [M_fun, hnt, hx]
        have hle₂ : M_fun ≤ᵐ[μ] (g : α → ℝ) :=
          ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge
            (ae_add_measure_iff.mpr ⟨hle₂_t, hle₂_tc⟩)
        have hmem : MemLp M_fun p μ :=
          MemLp.mono' ((Lp.memLp f₀).norm.add (Lp.memLp g).norm) hM_meas.aestronglyMeasurable
            ((hle₁.and hle₂).mono fun x ⟨hx₁, hx₂⟩ ↦ by
              simp only [Pi.add_apply, Real.norm_eq_abs]
              rcases le_or_gt 0 (M_fun x) with hMx | hMx
              · rw [abs_of_nonneg hMx]
                exact (hx₂.trans (le_abs_self (g x))).trans
                  (le_add_of_nonneg_left (abs_nonneg (f₀ x)))
              · rw [abs_of_neg hMx]
                exact ((neg_le_neg hx₁).trans (neg_le_abs (f₀ x))).trans
                  (le_add_of_nonneg_right (abs_nonneg (g x))))
        hmem.toLp M_fun
      else 0
    sInf s :=
      if h : s.Nonempty ∧ BddBelow s then
        let f₀ : Lp ℝ p μ := h.1.choose
        let hf₀ : f₀ ∈ s := h.1.choose_spec
        let g : Lp ℝ p μ := h.2.choose
        let hg : g ∈ lowerBounds s := h.2.choose_spec
        let h₀ := ((Lp.memLp f₀).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
        let h₁ := ((Lp.memLp g).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
        let t₀ : Set α := h₀.choose
        let ht₀ : MeasurableSet t₀ := h₀.choose_spec.1
        let hf₀0 : (f₀ : α → ℝ) =ᵐ[μ.restrict t₀ᶜ] 0 := h₀.choose_spec.2.1
        letI : SigmaFinite (μ.restrict t₀) := h₀.choose_spec.2.2
        let t₁ : Set α := h₁.choose
        let ht₁ : MeasurableSet t₁ := h₁.choose_spec.1
        let hg0 : (g : α → ℝ) =ᵐ[μ.restrict t₁ᶜ] 0 := h₁.choose_spec.2.1
        letI : SigmaFinite (μ.restrict t₁) := h₁.choose_spec.2.2
        let t : Set α := t₀ ∪ t₁
        have ht : MeasurableSet t := ht₀.union ht₁
        haveI : SigmaFinite (μ.restrict t) := inferInstance
        haveI : Nonempty s := h.1.to_subtype
        let M_fun : α → ℝ := t.indicator (iEssInf (μ.restrict t) (fun f : s ↦ (f.1 : α → ℝ)))
        have hM_meas : StronglyMeasurable M_fun := (stronglyMeasurable_iEssInf _ _).indicator ht
        have hbdd_t : ∃ Y : α → ℝ, ∀ f : s, Y ≤ᵐ[μ.restrict t] (f.1 : α → ℝ) :=
          ⟨g, fun f ↦ ae_restrict_of_ae ((Lp.coeFn_le g f.1).mpr (hg f.2))⟩
        have hle₁_t : (g : α → ℝ) ≤ᵐ[μ.restrict t] M_fun := by
          filter_upwards
            [ae_le_iEssInf_of_bddBelow (fun f : s ↦ (Lp.aestronglyMeasurable f.1).aemeasurable.restrict)
              (fun f : s ↦ ae_restrict_of_ae ((Lp.coeFn_le g f.1).mpr (hg f.2))),
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        have hle₁_tc : (g : α → ℝ) ≤ᵐ[μ.restrict tᶜ] M_fun := by
          have hg_tc : (g : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_right) le_rfl)
              hg0
          filter_upwards [hg_tc, ae_restrict_mem ht.compl] with x hx hxtc
          have hnt : x ∉ t := hxtc
          simp [M_fun, hnt, hx]
        have hle₁ : (g : α → ℝ) ≤ᵐ[μ] M_fun :=
          ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge
            (ae_add_measure_iff.mpr ⟨hle₁_t, hle₁_tc⟩)
        have hle₂_t : M_fun ≤ᵐ[μ.restrict t] (f₀ : α → ℝ) := by
          filter_upwards
            [iEssInf_le_ae_of_bddBelow (fun f : s ↦ (Lp.aestronglyMeasurable f.1).aemeasurable.restrict) hbdd_t ⟨f₀, hf₀⟩,
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        have hle₂_tc : M_fun ≤ᵐ[μ.restrict tᶜ] (f₀ : α → ℝ) := by
          have hf₀_tc : (f₀ : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_left) le_rfl)
              hf₀0
          filter_upwards [hf₀_tc, ae_restrict_mem ht.compl] with x hx hxtc
          have hnt : x ∉ t := hxtc
          simp [M_fun, hnt, hx]
        have hle₂ : M_fun ≤ᵐ[μ] (f₀ : α → ℝ) :=
          ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge
            (ae_add_measure_iff.mpr ⟨hle₂_t, hle₂_tc⟩)
        have hmem : MemLp M_fun p μ :=
          MemLp.mono' ((Lp.memLp g).norm.add (Lp.memLp f₀).norm) hM_meas.aestronglyMeasurable
            ((hle₁.and hle₂).mono fun x ⟨hx₁, hx₂⟩ ↦ by
              simp only [Pi.add_apply, Real.norm_eq_abs]
              rcases le_or_gt 0 (M_fun x) with hMx | hMx
              · rw [abs_of_nonneg hMx]
                exact (hx₂.trans (le_abs_self (f₀ x))).trans
                  (le_add_of_nonneg_left (abs_nonneg (g x)))
              · rw [abs_of_neg hMx]
                exact ((neg_le_neg hx₁).trans (neg_le_abs (g x))).trans
                  (le_add_of_nonneg_right (abs_nonneg (f₀ x))))
        hmem.toLp M_fun
      else 0
    isLUB_csSup s hne hbdd := by
      have hcond : s.Nonempty ∧ BddAbove s := ⟨hne, hbdd⟩
      let f₀ : Lp ℝ p μ := hcond.1.choose
      have hf₀ : f₀ ∈ s := hcond.1.choose_spec
      let g : Lp ℝ p μ := hcond.2.choose
      have hg : g ∈ upperBounds s := hcond.2.choose_spec
      let h₀ := ((Lp.memLp f₀).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
      let h₁ := ((Lp.memLp g).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
      let t₀ : Set α := h₀.choose
      have ht₀ : MeasurableSet t₀ := h₀.choose_spec.1
      have hf₀0 : (f₀ : α → ℝ) =ᵐ[μ.restrict t₀ᶜ] 0 := h₀.choose_spec.2.1
      have : SigmaFinite (μ.restrict t₀) := h₀.choose_spec.2.2
      let t₁ : Set α := h₁.choose
      have ht₁ : MeasurableSet t₁ := h₁.choose_spec.1
      have hg0 : (g : α → ℝ) =ᵐ[μ.restrict t₁ᶜ] 0 := h₁.choose_spec.2.1
      have : SigmaFinite (μ.restrict t₁) := h₁.choose_spec.2.2
      let t : Set α := t₀ ∪ t₁
      have ht : MeasurableSet t := ht₀.union ht₁
      have : SigmaFinite (μ.restrict t) := inferInstance
      have : Nonempty s := hne.to_subtype
      let M_fun : α → ℝ := t.indicator (iEssSup (μ.restrict t) (fun f : s ↦ (f.1 : α → ℝ)))
      have hbdd_t : ∃ Y : α → ℝ, ∀ f : s, (f.1 : α → ℝ) ≤ᵐ[μ.restrict t] Y :=
        ⟨g, fun f ↦ ae_restrict_of_ae ((Lp.coeFn_le f.1 g).mpr (hg f.2))⟩
      refine ⟨fun f hf ↦ ?_, fun u hu ↦ ?_⟩
      · rw [← Lp.coeFn_le]
        simp only [hcond, and_self, ↓reduceDIte]
        refine Filter.EventuallyLE.trans_eq ?_ (MemLp.coeFn_toLp _).symm
        change (f : α → ℝ) ≤ᵐ[μ] M_fun
        refine ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
        · filter_upwards
            [le_iEssSup_ae_of_bddAbove (fun k : s ↦ (Lp.aestronglyMeasurable k.1).aemeasurable.restrict) hbdd_t ⟨f, hf⟩,
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        · have hg_tc : (g : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_right) le_rfl)
              hg0
          filter_upwards [ae_restrict_of_ae ((Lp.coeFn_le f g).mpr (hg hf)), hg_tc,
            ae_restrict_mem ht.compl] with x hfg hgx hxtc
          have hnt : x ∉ t := hxtc
          simpa [M_fun, hnt, hgx] using hfg
      · rw [← Lp.coeFn_le]
        simp only [hcond, and_self, ↓reduceDIte]
        refine Filter.EventuallyEq.trans_le (MemLp.coeFn_toLp _) ?_
        change M_fun ≤ᵐ[μ] (u : α → ℝ)
        refine ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
        · filter_upwards
            [iEssSup_ae_le_of_bddAbove (fun k : s ↦ (Lp.aestronglyMeasurable k.1).aemeasurable.restrict)
              (fun k : s ↦ ae_restrict_of_ae ((Lp.coeFn_le k.1 u).mpr (hu k.2))),
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        · have hf₀_tc : (f₀ : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_left) le_rfl)
              hf₀0
          filter_upwards [ae_restrict_of_ae ((Lp.coeFn_le f₀ u).mpr (hu hf₀)), hf₀_tc,
            ae_restrict_mem ht.compl] with x hf₀u hf₀x hxtc
          have hnt : x ∉ t := hxtc
          simpa [M_fun, hnt, hf₀x] using hf₀u
    isGLB_csInf s hne hbdd := by
      have hcond : s.Nonempty ∧ BddBelow s := ⟨hne, hbdd⟩
      let f₀ : Lp ℝ p μ := hcond.1.choose
      have hf₀ : f₀ ∈ s := hcond.1.choose_spec
      let g : Lp ℝ p μ := hcond.2.choose
      have hg : g ∈ lowerBounds s := hcond.2.choose_spec
      let h₀ := ((Lp.memLp f₀).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
      let h₁ := ((Lp.memLp g).aefinStronglyMeasurable hp0 hpTop).exists_set_sigmaFinite
      let t₀ : Set α := h₀.choose
      have ht₀ : MeasurableSet t₀ := h₀.choose_spec.1
      have hf₀0 : (f₀ : α → ℝ) =ᵐ[μ.restrict t₀ᶜ] 0 := h₀.choose_spec.2.1
      have : SigmaFinite (μ.restrict t₀) := h₀.choose_spec.2.2
      let t₁ : Set α := h₁.choose
      have ht₁ : MeasurableSet t₁ := h₁.choose_spec.1
      have hg0 : (g : α → ℝ) =ᵐ[μ.restrict t₁ᶜ] 0 := h₁.choose_spec.2.1
      have : SigmaFinite (μ.restrict t₁) := h₁.choose_spec.2.2
      let t : Set α := t₀ ∪ t₁
      have ht : MeasurableSet t := ht₀.union ht₁
      have : SigmaFinite (μ.restrict t) := inferInstance
      have : Nonempty s := hne.to_subtype
      let M_fun : α → ℝ := t.indicator (iEssInf (μ.restrict t) (fun f : s ↦ (f.1 : α → ℝ)))
      have hbdd_t : ∃ Y : α → ℝ, ∀ f : s, Y ≤ᵐ[μ.restrict t] (f.1 : α → ℝ) :=
        ⟨g, fun f ↦ ae_restrict_of_ae ((Lp.coeFn_le g f.1).mpr (hg f.2))⟩
      refine ⟨fun f hf ↦ ?_, fun l hl ↦ ?_⟩
      · rw [← Lp.coeFn_le]
        simp only [hcond, and_self, ↓reduceDIte]
        refine Filter.EventuallyEq.trans_le (MemLp.coeFn_toLp _) ?_
        change M_fun ≤ᵐ[μ] (f : α → ℝ)
        refine ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
        · filter_upwards
            [iEssInf_le_ae_of_bddBelow (fun k : s ↦ (Lp.aestronglyMeasurable k.1).aemeasurable.restrict) hbdd_t ⟨f, hf⟩,
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        · have hg_tc : (g : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_right) le_rfl)
              hg0
          filter_upwards [ae_restrict_of_ae ((Lp.coeFn_le g f).mpr (hg hf)), hg_tc,
            ae_restrict_mem ht.compl] with x hgf hgx hxtc
          have hnt : x ∉ t := hxtc
          simpa [M_fun, hnt, hgx] using hgf
      · rw [← Lp.coeFn_le]
        simp only [hcond, and_self, ↓reduceDIte]
        refine Filter.EventuallyLE.trans_eq ?_ (MemLp.coeFn_toLp _).symm
        change (l : α → ℝ) ≤ᵐ[μ] M_fun
        refine ae_mono (Measure.restrict_add_restrict_compl (μ := μ) ht).ge (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
        · filter_upwards
            [ae_le_iEssInf_of_bddBelow (fun k : s ↦ (Lp.aestronglyMeasurable k.1).aemeasurable.restrict)
              (fun k : s ↦ ae_restrict_of_ae ((Lp.coeFn_le l k.1).mpr (hl k.2))),
             ae_restrict_mem ht] with x hx hxt
          simpa [M_fun, hxt] using hx
        · have hf₀_tc : (f₀ : α → ℝ) =ᵐ[μ.restrict tᶜ] 0 :=
            ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr Set.subset_union_left) le_rfl)
              hf₀0
          filter_upwards [ae_restrict_of_ae ((Lp.coeFn_le l f₀).mpr (hl hf₀)), hf₀_tc,
            ae_restrict_mem ht.compl] with x hlf₀ hf₀x hxtc
          have hnt : x ∉ t := hxtc
          simpa [M_fun, hnt, hf₀x] using hlf₀ }

/-- `Lp ℝ p μ → (α →ₘ[μ] ℝ)` preserves `sSup` of nonempty bounded-above sets. -/
theorem coe_sSup_Lp_eq_sSup_image [SFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ((sSup s : Lp ℝ p μ) : α →ₘ[μ] ℝ) = sSup (Subtype.val '' s) := by
  sorry

/-- `Lp ℝ p μ → (α →ₘ[μ] ℝ)` preserves `sInf` of nonempty bounded-below sets. -/
theorem coe_sInf_Lp_eq_sInf_image [SFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddBelow s) :
    ((sInf s : Lp ℝ p μ) : α →ₘ[μ] ℝ) = sInf (Subtype.val '' s) := by
  sorry

/-- Representative of `sSup s` in `Lp ℝ p μ` matches `iEssSup`. -/
theorem coeFn_sSup_Lp [SFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ⇑(sSup s) =ᵐ[μ] iEssSup μ (fun f : s ↦ (f.1 : α → ℝ)) := by
  sorry

/-- Super Dedekind completeness of `Lp ℝ p μ` on `[SFinite μ]` (Fremlin 243H). -/
theorem exists_countable_sSup_Lp [SFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ t ⊆ s, t.Countable ∧ t.Nonempty ∧ sSup s = sSup t := by
  sorry

/-- Arbitrary-measure super Dedekind completeness of `Lp ℝ p μ` for `0 < p < ∞` (Fremlin 243H). -/
theorem exists_countable_isLUB_Lp_of_bddAbove {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    {s : Set (Lp ℝ p μ)} (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ (M : Lp ℝ p μ) (t : Set (Lp ℝ p μ)),
      t ⊆ s ∧ t.Countable ∧ t.Nonempty ∧ IsLUB s M ∧ IsLUB t M := by
  sorry

/-- Agreement of `conditionallyCompleteLatticeLpRealOfPosNeTop` with scoped `sSup` on `[SFinite μ]`.
-/
theorem conditionallyCompleteLatticeLpRealOfPosNeTop_sSup_eq [SFinite μ]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ∞) {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    @sSup (Lp ℝ p μ) (conditionallyCompleteLatticeLpRealOfPosNeTop (μ := μ) hp0 hpTop).toSupSet s =
      sSup s := by
  sorry

/-- Order continuity of `‖·‖_p` (`1 ≤ p < ∞`) on an arbitrary measure space (Meyer-Nieberg §2.4;
Aliprantis–Burkinshaw Thm. 4.9). -/
theorem tendsto_norm_sub_of_directedOn_isLUB {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {s : Set (Lp ℝ p μ)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {M : Lp ℝ p μ} (hM : IsLUB s M) :
    ∀ ε > 0, ∃ f ∈ s, ∀ g ∈ s, f ≤ g → ‖M - g‖ < ε := by
  sorry

/-- Levi/KB-space norm-supremum property of `Lp ℝ p μ` (`1 ≤ p < ∞`; Meyer-Nieberg §2.4). -/
theorem exists_isLUB_and_norm_eq_iSup_Lp_of_directedOn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {s : Set (Lp ℝ p μ)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (hnn : ∀ f ∈ s, 0 ≤ f) (hbdd : BddAbove (norm '' s)) :
    ∃ M : Lp ℝ p μ, IsLUB s M ∧ ‖M‖ = ⨆ f : s, ‖f.1‖ ∧
      ∀ ε > 0, ∃ f ∈ s, ∀ g ∈ s, f ≤ g → ‖M - g‖ < ε := by
  sorry

/-- Order-boundedness in `Lp ℝ ∞ μ` iff uniform `μ`-a.e. constant upper bound. -/
theorem bddAbove_Lp_top_iff [SFinite μ] {s : Set (Lp ℝ ∞ μ)} :
    BddAbove s ↔ ∃ C : ℝ, ∀ f ∈ s, (f : α → ℝ) ≤ᵐ[μ] fun _ ↦ C := by
  sorry

/-- `M`-space norm identity `‖sSup s‖ = ⨆ f : s, ‖f.1‖` in `Lp ℝ ∞ μ` (Meyer-Nieberg §2.4; Fremlin
243H). -/
theorem norm_sSup_Lp_top_of_nonneg [SFinite μ] {s : Set (Lp ℝ ∞ μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) (hnn : ∀ f ∈ s, 0 ≤ f) :
    ‖sSup s‖ = ⨆ f : s, ‖f.1‖ := by
  sorry

end Layer2_3

/-! ## Layer 3: Directed families, measurable pasting, and limit theorems -/

/-! ### §3.1 Monotone realizing sequences for directed families -/

section Layer3_1

variable {α β ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Monotone realizing sequence for an upward-directed family (Neveu Prop. VI-1-1; Föllmer–Schied
Thm. A.37). -/
theorem exists_seq_monotone_ae_tendsto_iEssSup [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∃ u : ℕ → ι, (∀ n, X (u n) ≤ᵐ[μ] X (u (n + 1))) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssSup μ X ω)) := by
  sorry

/-- Antitone realizing sequence for a downward-directed family. -/
theorem exists_seq_antitone_ae_tendsto_iEssInf [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X) :
    ∃ u : ℕ → ι, (∀ n, X (u (n + 1)) ≤ᵐ[μ] X (u n)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssInf μ X ω)) := by
  sorry

/-- Monotone realizing sequence for a bounded-above upward-directed family (Föllmer–Schied Thm.
A.37). -/
theorem exists_seq_monotone_ae_tendsto_iEssSup_of_bddAbove [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∃ u : ℕ → ι, (∀ n, X (u n) ≤ᵐ[μ] X (u (n + 1))) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssSup μ X ω)) := by
  sorry

/-- Antitone realizing sequence for a bounded-below downward-directed family. -/
theorem exists_seq_antitone_ae_tendsto_iEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X) :
    ∃ u : ℕ → ι, (∀ n, X (u (n + 1)) ≤ᵐ[μ] X (u n)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssInf μ X ω)) := by
  sorry

/-- Monotone realizing sequence converging in measure to `iEssSup`. -/
theorem exists_seq_monotone_tendstoInMeasure_iEssSup {μ : Measure α} [IsFiniteMeasure μ]
    [Nonempty ι] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∃ u : ℕ → ι, (∀ n, X (u n) ≤ᵐ[μ] X (u (n + 1))) ∧
      TendstoInMeasure μ (fun n ↦ X (u n)) atTop (iEssSup μ X) := by
  sorry

/-- Monotone sequence in a directed subset of `TauCeti.L0 ℝ μ` converging to `sSup s`. -/
theorem exists_seq_monotone_tendsto_l0_sSup {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set (TauCeti.L0 ℝ μ)} (hne : s.Nonempty) (hbdd : BddAbove s)
    (hdir : DirectedOn (· ≤ ·) s) :
    ∃ f : ℕ → TauCeti.L0 ℝ μ, (∀ n, f n ∈ s) ∧ Monotone f ∧ Tendsto f atTop (𝓝 (sSup s)) := by
  sorry

end Layer3_1

/-! ### §3.2 Finite and countable `m`-measurable pasting, pasting hulls, and `ε`-approximation -/

section Layer3_2

variable {α β ι : Type*}

open scoped Classical in
/-- Closure of `X` under binary `m`-measurable pasting modulo `μ`-null sets (Neveu §VI-1;
Karatzas–Shreve App. A §A.1). -/
def IsPasteClosedAE (m : MeasurableSpace α) {_m0 : MeasurableSpace α} (μ : Measure α)
    (X : ι → α → β) : Prop :=
  ∀ (i j : ι) ⦃A : Set α⦄, MeasurableSet[m] A →
    ∃ k : ι, X k =ᵐ[μ] A.piecewise (X i) (X j)

/-- Binary `m`-measurable decision trees indexing the pasting hull of a family. -/
inductive PasteTree {α : Type*} (m : MeasurableSpace α) (ι : Type*)
  | leaf (i : ι) : PasteTree m ι
  | node {A : Set α} (hA : MeasurableSet[m] A) (t₁ t₂ : PasteTree m ι) : PasteTree m ι

/-- `PasteTree m ι` is nonempty when `ι` is nonempty. -/
instance instNonemptyPasteTree {m : MeasurableSpace α} [Nonempty ι] : Nonempty (PasteTree m ι) :=
  ⟨.leaf (Classical.arbitrary ι)⟩

open scoped Classical in
/-- Evaluation of a `PasteTree m ι` via iterated `Set.piecewise`. -/
def PasteTree.eval {m : MeasurableSpace α} (X : ι → α → β) : PasteTree m ι → α → β
  | .leaf i => X i
  | .node (A := A) _ t₁ t₂ => A.piecewise (t₁.eval X) (t₂.eval X)

/-- Closure of a family under nonempty finite pointwise suprema. -/
def finsetSupClosure [SemilatticeSup β] (X : ι → α → β)
    (F : {F : Finset ι // F.Nonempty}) : α → β :=
  fun ω ↦ F.1.sup' F.2 (fun i ↦ X i ω)

/-- Equivalence of `IsPasteClosedAE` with `A.indicator (X i) + Aᶜ.indicator (X j)`. -/
theorem isPasteClosedAE_iff_indicator_add [AddZeroClass β]
    (m : MeasurableSpace α) {_m0 : MeasurableSpace α} (μ : Measure α) (X : ι → α → β) :
    IsPasteClosedAE m μ X ↔
      ∀ (i j : ι) ⦃A : Set α⦄, MeasurableSet[m] A →
        ∃ k : ι, X k =ᵐ[μ] A.indicator (X i) + Aᶜ.indicator (X j) := by
  sorry

/-- `PasteTree.eval` preserves `Measurable[m]`. -/
theorem PasteTree.measurable_eval [MeasurableSpace β]
    {m : MeasurableSpace α} {X : ι → α → β} (hX : ∀ i, Measurable[m] (X i))
    (t : PasteTree m ι) :
    Measurable[m] (t.eval X) := by
  sorry

variable {m : MeasurableSpace α} [m0 : MeasurableSpace α]

/-- `PasteTree.eval` preserves `AEMeasurable`. -/
theorem PasteTree.aemeasurable_eval [MeasurableSpace β]
    (hm : m ≤ m0) {μ : Measure α} {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (t : PasteTree m ι) :
    AEMeasurable (t.eval X) μ := by
  sorry

/-- Binary join closure from `m`-measurable pasting (Neveu §VI-1; Karatzas–Shreve App. A §A.1). -/
theorem IsPasteClosedAE.exists_ae_eq_sup [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X)
    (hmX : ∀ i, ∃ f : α → β, Measurable[m] f ∧ X i =ᵐ[μ] f) (i j : ι) :
    ∃ k : ι, X k =ᵐ[μ] X i ⊔ X j := by
  sorry

/-- Binary meet closure from `m`-measurable pasting. -/
theorem IsPasteClosedAE.exists_ae_eq_inf [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X)
    (hmX : ∀ i, ∃ f : α → β, Measurable[m] f ∧ X i =ᵐ[μ] f) (i j : ι) :
    ∃ k : ι, X k =ᵐ[μ] X i ⊓ X j := by
  sorry

/-- Upward directedness from `m`-measurable pasting (Neveu §VI-1). -/
theorem IsPasteClosedAE.directed_le [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X)
    (hmX : ∀ i, ∃ f : α → β, Measurable[m] f ∧ X i =ᵐ[μ] f) :
    Directed (· ≤ᵐ[μ] ·) X := by
  sorry

/-- Downward directedness from `m`-measurable pasting. -/
theorem IsPasteClosedAE.directed_ge [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X)
    (hmX : ∀ i, ∃ f : α → β, Measurable[m] f ∧ X i =ᵐ[μ] f) :
    Directed (fun a b ↦ b ≤ᵐ[μ] a) X := by
  sorry

/-- The `PasteTree` hull is `IsPasteClosedAE m μ`. -/
theorem isPasteClosedAE_pasteTree_eval (μ : Measure α) (X : ι → α → β) :
    IsPasteClosedAE m μ (fun t : PasteTree m ι ↦ t.eval X) :=
  fun t₁ t₂ _ hA ↦ ⟨.node hA t₁ t₂, EventuallyEq.rfl⟩

/-- The `PasteTree` hull of an `m`-measurable family is upward-directed. -/
theorem directed_le_pasteTree_eval [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) {X : ι → α → β} (hX : ∀ i, Measurable[m] (X i)) :
    Directed (· ≤ᵐ[μ] ·) (fun t : PasteTree m ι ↦ t.eval X) := by
  sorry

/-- `PasteTree` closure preserves `iEssSup` (complete order). -/
theorem iEssSup_pasteTree_eval_ae_eq [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) {μ : Measure α} [SFinite μ]
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun t : PasteTree m ι ↦ t.eval X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- `PasteTree` closure preserves `iEssSup` on bounded-above real families. -/
theorem iEssSup_pasteTree_eval_real_ae_eq [Nonempty ι] (hm : m ≤ m0)
    {μ : Measure α} [SFinite μ] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (fun t : PasteTree m ι ↦ t.eval X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- `finsetSupClosure X` is upward-directed in `≤ᵐ[μ]`. -/
theorem directed_le_finsetSupClosure [SemilatticeSup β] (μ : Measure α) (X : ι → α → β) :
    Directed (· ≤ᵐ[μ] ·) (finsetSupClosure X) := by
  classical
  intro F G
  refine ⟨⟨F.1 ∪ G.1, F.2.mono Finset.subset_union_left⟩,
    ae_of_all μ fun ω ↦ Finset.sup'_mono (f := fun i ↦ X i ω) Finset.subset_union_left F.2,
    ae_of_all μ fun ω ↦ Finset.sup'_mono (f := fun i ↦ X i ω) Finset.subset_union_right G.2⟩

/-- Finite-supremum closure preserves `iEssSup` (complete order). -/
theorem iEssSup_finsetSupClosure_ae_eq [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (finsetSupClosure X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- Finite-supremum closure preserves `iEssSup` on bounded-above real families. -/
theorem iEssSup_finsetSupClosure_real_ae_eq [Nonempty ι] {μ : Measure α} [SFinite μ]
    {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (finsetSupClosure X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- Closure of `X` under countable `m`-measurable partitions modulo `μ`-null sets. -/
def IsCountablyPasteClosedAE (m : MeasurableSpace α) {_m0 : MeasurableSpace α} (μ : Measure α)
    (X : ι → α → β) : Prop :=
  ∀ (A : ℕ → Set α) (u : ℕ → ι),
    (∀ n, MeasurableSet[m] (A n)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      (⋃ n, A n = Set.univ) →
      ∃ k : ι, ∀ n, ∀ᵐ ω ∂μ, ω ∈ A n → X k ω = X (u n) ω

/-- Countable pasting implies binary pasting. -/
theorem IsCountablyPasteClosedAE.isPasteClosedAE {μ : Measure α} {X : ι → α → β}
    (hcp : IsCountablyPasteClosedAE m μ X) :
    IsPasteClosedAE m μ X := by
  sorry

/-- Global `ε`-approximation `iEssSup μ X - ε ≤ᵐ[μ] X k` from countable pasting. -/
theorem exists_sub_eps_le_of_isCountablyPasteClosedAE [Nonempty ι] (hm : m ≤ m0)
    {μ : Measure α} [SFinite μ] {X : ι → α → ℝ}
    (hmX : ∀ i, ∃ f : α → ℝ, Measurable[m] f ∧ X i =ᵐ[μ] f)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hcp : IsCountablyPasteClosedAE m μ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ι, iEssSup μ X - (fun _ ↦ ε) ≤ᵐ[μ] X k := by
  sorry

/-- In-measure `ε`-`δ` approximation from finite pasting. -/
theorem exists_measure_lt_of_isPasteClosedAE [Nonempty ι] {μ : Measure α} [IsFiniteMeasure μ]
    {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hmX : ∀ i, ∃ f : α → ℝ, Measurable[m] f ∧ X i =ᵐ[μ] f)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hpaste : IsPasteClosedAE m μ X) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ k : ι, μ {ω | ε < iEssSup μ X ω - X k ω} < δ := by
  sorry

/-- `L¹` `ε`-approximation from finite pasting. -/
theorem exists_integral_sub_lt_of_isPasteClosedAE [Nonempty ι] {μ : Measure α} [SFinite μ]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hmX : ∀ i, ∃ f : α → ℝ, Measurable[m] f ∧ X i =ᵐ[μ] f)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) (hintSup : Integrable (iEssSup μ X) μ)
    (hpaste : IsPasteClosedAE m μ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ι, ∫ ω, (iEssSup μ X ω - X k ω) ∂μ < ε := by
  sorry

end Layer3_2

/-! ### §3.3 Monotone convergence, uncountable directed-net Fatou, and dominated convergence -/

section Layer3_3

variable {α β ι : Type*} [MeasurableSpace α]

/-- Filter-indexed essential limit inferior `iEssSup_{s ∈ l} iEssInf_{i ∈ s} X i`. -/
def essLiminf [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (l : Filter ι) (X : ι → α → β) : α → β :=
  iEssSup μ (fun s : {s : Set ι // s ∈ l} ↦ iEssInf μ (fun i : s.1 ↦ X i.1))

/-- Filter-indexed essential limit superior `iEssInf_{s ∈ l} iEssSup_{i ∈ s} X i`. -/
def essLimsup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (l : Filter ι) (X : ι → α → β) : α → β :=
  iEssInf μ (fun s : {s : Set ι // s ∈ l} ↦ iEssSup μ (fun i : s.1 ↦ X i.1))

variable {μ : Measure α} [SFinite μ]

/-- Pointwise agreement of `essLiminf` with `Filter.liminf` on countably generated filters. -/
theorem essLiminf_ae_eq_liminf_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] (l : Filter ι) [l.IsCountablyGenerated] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    essLiminf μ l X =ᵐ[μ] fun ω ↦ Filter.liminf (fun i ↦ X i ω) l := by
  sorry

/-- Pointwise agreement of `essLimsup` with `Filter.limsup` on countably generated filters. -/
theorem essLimsup_ae_eq_limsup_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] (l : Filter ι) [l.IsCountablyGenerated] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    essLimsup μ l X =ᵐ[μ] fun ω ↦ Filter.limsup (fun i ↦ X i ω) l := by
  sorry

/-- Monotone convergence for upward-directed `ℝ≥0∞` families (Neveu Prop. VI-1-1; El Karoui App.
A.1). -/
theorem lintegral_iEssSup_eq_iSup_lintegral {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∫⁻ ω, iEssSup μ X ω ∂μ = ⨆ i, ∫⁻ ω, X i ω ∂μ := by
  sorry

/-- General `lintegral` inequality for `iEssInf`. -/
theorem lintegral_iEssInf_le_iInf_lintegral {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    ∫⁻ ω, iEssInf μ X ω ∂μ ≤ ⨅ i, ∫⁻ ω, X i ω ∂μ := by
  sorry

/-- Downward monotone convergence for directed `ℝ≥0∞` families with a finite-integral member. -/
theorem lintegral_iEssInf_eq_iInf_lintegral [Nonempty ι] {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X)
    (hfin : ∃ i₀ : ι, ∫⁻ ω, X i₀ ω ∂μ ≠ ∞) :
    ∫⁻ ω, iEssInf μ X ω ∂μ = ⨅ i, ∫⁻ ω, X i ω ∂μ := by
  sorry

/-- Fatou's lemma for arbitrary nets via `essLiminf`. -/
theorem lintegral_essLiminf_le_liminf_lintegral (l : Filter ι) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    ∫⁻ ω, essLiminf μ l X ω ∂μ ≤ Filter.liminf (fun i ↦ ∫⁻ ω, X i ω ∂μ) l := by
  sorry

/-- Reverse Fatou's lemma for dominated nets via `essLimsup`. -/
theorem limsup_lintegral_le_lintegral_essLimsup {l : Filter ι} [l.NeBot] {X : ι → α → ℝ≥0∞}
    {G : α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hG : AEMeasurable G μ)
    (hGfin : ∫⁻ ω, G ω ∂μ ≠ ∞) (hle : ∀ᶠ i in l, X i ≤ᵐ[μ] G) :
    Filter.limsup (fun i ↦ ∫⁻ ω, X i ω ∂μ) l ≤ ∫⁻ ω, essLimsup μ l X ω ∂μ := by
  sorry

/-- Bochner Beppo Levi for upward-directed integrable real families (Neveu Prop. VI-1-1). -/
theorem integrable_and_integral_iEssSup_of_directed [Nonempty ι] {X : ι → α → ℝ}
    (hint : ∀ i, Integrable (X i) μ) (hdir : Directed (· ≤ᵐ[μ] ·) X)
    (hbdd : BddAbove (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    (∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) ∧ Integrable (iEssSup μ X) μ ∧
      ∫ ω, iEssSup μ X ω ∂μ = ⨆ i, ∫ ω, X i ω ∂μ := by
  sorry

/-- Dual Bochner Beppo Levi for downward-directed integrable real families. -/
theorem integrable_and_integral_iEssInf_of_directed [Nonempty ι] {X : ι → α → ℝ}
    (hint : ∀ i, Integrable (X i) μ) (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X)
    (hbdd : BddBelow (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    (∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) ∧ Integrable (iEssInf μ X) μ ∧
      ∫ ω, iEssInf μ X ω ∂μ = ⨅ i, ∫ ω, X i ω ∂μ := by
  sorry

/-- `L¹` dominated convergence for arbitrary nets via `essLimsup`. -/
theorem tendsto_eLpNorm_one_of_essLimsup_enorm_sub_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} [l.NeBot] {X : ι → α → E} {X_lim : α → E} {G : α → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hlim : AEStronglyMeasurable X_lim μ)
    (hG : Integrable G μ) (hdom : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ G ω)
    (hconv : essLimsup μ l (fun i ω ↦ ‖X i ω - X_lim ω‖ₑ) =ᵐ[μ] 0) :
    Tendsto (fun i ↦ eLpNorm (X i - X_lim) 1 μ) l (𝓝 0) := by
  sorry

/-- Bochner dominated convergence for arbitrary nets via `essLimsup`. -/
theorem tendsto_integral_of_essLimsup_enorm_sub_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter ι} [l.NeBot] {X : ι → α → E} {X_lim : α → E} {G : α → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hlim : AEStronglyMeasurable X_lim μ)
    (hG : Integrable G μ) (hdom : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ G ω)
    (hconv : essLimsup μ l (fun i ω ↦ ‖X i ω - X_lim ω‖ₑ) =ᵐ[μ] 0) :
    Tendsto (fun i ↦ ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, X_lim ω ∂μ)) := by
  sorry

end Layer3_3

/-! ## Layer 4: Commutation and dynamic programming with conditional expectations -/

/-! ### §4.1 `condLExp` sequential/indicator foundations and general inequalities -/

section Layer4_1

variable {α ι : Type*} {m : MeasurableSpace α} [m0 : MeasurableSpace α] {μ : Measure α}

/-- Sequential conditional monotone convergence for `condLExp`. -/
theorem condLExp_iSup_of_monotone (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hmono : ∀ n, f n ≤ᵐ[μ] f (n + 1)) :
    μ⁻[fun ω ↦ ⨆ n, f n ω | m] =ᵐ[μ] fun ω ↦ ⨆ n, μ⁻[f n | m] ω := by
  sorry

/-- Sequential conditional Fatou's lemma for `condLExp`. -/
theorem condLExp_liminf_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    μ⁻[fun ω ↦ Filter.liminf (fun n ↦ f n ω) atTop | m] ≤ᵐ[μ]
      fun ω ↦ Filter.liminf (fun n ↦ μ⁻[f n | m] ω) atTop := by
  sorry

/-- Pulling an `m`-measurable indicator out of `condLExp`. -/
theorem condLExp_indicator (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {A : Set α} (hA : MeasurableSet[m] A) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    μ⁻[A.indicator f | m] =ᵐ[μ] A.indicator (μ⁻[f | m]) := by
  sorry

/-- General inequality `iEssSup (μ⁻[X i | m]) ≤ᵐ[μ] μ⁻[iEssSup X | m]` (Neveu §VI-1). -/
theorem iEssSup_condLExp_le_condLExp_iEssSup (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun i ↦ μ⁻[X i | m]) ≤ᵐ[μ] μ⁻[iEssSup μ X | m] := by
  sorry

/-- General inequality `μ⁻[iEssInf X | m] ≤ᵐ[μ] iEssInf (μ⁻[X i | m])`. -/
theorem condLExp_iEssInf_le_iEssInf_condLExp (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    μ⁻[iEssInf μ X | m] ≤ᵐ[μ] iEssInf μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- General inequality `iEssSup (μ[X i | m]) ≤ᵐ[μ] μ[iEssSup X | m]` (Neveu §VI-1). -/
theorem iEssSup_condExp_le_condExp_iEssSup [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) (hintSup : Integrable (iEssSup μ X) μ) :
    iEssSup μ (fun i ↦ μ[X i | m]) ≤ᵐ[μ] μ[iEssSup μ X | m] := by
  sorry

/-- General inequality `μ[iEssInf X | m] ≤ᵐ[μ] iEssInf (μ[X i | m])`. -/
theorem condExp_iEssInf_le_iEssInf_condExp [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) (hintInf : Integrable (iEssInf μ X) μ) :
    μ[iEssInf μ X | m] ≤ᵐ[μ] iEssInf μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- General `iEssSup` inequality for `TauCeti.IsRelativeCondExp`. -/
theorem iEssSup_le_of_isRelativeCondExp [SFinite μ] [Nonempty ι] (hm : m ≤ m0)
    {X g : ι → α → ℝ} {gSup : α → ℝ}
    (hσ : ∀ i, TauCeti.SigmaIntegrable m (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hσSup : TauCeti.SigmaIntegrable m (iEssSup μ X) μ)
    (hg : ∀ i, TauCeti.IsRelativeCondExp hm μ (X i) (g i))
    (hgSup : TauCeti.IsRelativeCondExp hm μ (iEssSup μ X) gSup) :
    iEssSup μ g ≤ᵐ[μ] gSup := by
  sorry

end Layer4_1

/-! ### §4.2 Commutation for directed families (`condLExp`, `condExpKernel`, `condExp`, `IsRelativeCondExp`) -/

section Layer4_2

variable {α ι : Type*} {m : MeasurableSpace α} [m0 : MeasurableSpace α] {μ : Measure α}

/-- Commutation of `condLExp` with directed `iEssSup` (Neveu Prop. VI-1-1; El Karoui App. A.2). -/
theorem condLExp_iEssSup_ae_eq [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    μ⁻[iEssSup μ X | m] =ᵐ[μ] iEssSup μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Commutation of `condLExp` with downward-directed `iEssInf` (El Karoui App. A.2). -/
theorem condLExp_iEssInf_ae_eq [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X) (hfin : ∃ i₀ : ι, ∀ᵐ ω ∂μ, μ⁻[X i₀ | m] ω ≠ ∞) :
    μ⁻[iEssInf μ X | m] =ᵐ[μ] iEssInf μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Net conditional Fatou's lemma for `condLExp` along an arbitrary filter. -/
theorem condLExp_essLiminf_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (l : Filter ι) {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    μ⁻[essLiminf μ l X | m] ≤ᵐ[μ] essLiminf μ l (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Bridge between `condLExp` and `ProbabilityTheory.condExpKernel`. -/
theorem condLExp_ae_eq_lintegral_condExpKernel [StandardBorelSpace α] [IsFiniteMeasure μ]
    (hm : m ≤ m0) {X : α → ℝ≥0∞} (hX : AEMeasurable X μ) :
    μ⁻[X | m] =ᵐ[μ] fun ω ↦ ∫⁻ y, X y ∂condExpKernel μ m ω := by
  sorry

/-- Commutation of `condExpKernel` integration with directed `iEssSup`. -/
theorem lintegral_condExpKernel_iEssSup_ae_eq [StandardBorelSpace α] [IsFiniteMeasure μ]
    [Nonempty ι] (hm : m ≤ m0) {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    (fun ω ↦ ∫⁻ y, iEssSup μ X y ∂condExpKernel μ m ω) =ᵐ[μ]
      iEssSup μ (fun i ω ↦ ∫⁻ y, X i y ∂condExpKernel μ m ω) := by
  sorry

/-- Commutation of Bochner `condExp` with directed `iEssSup` under bounded integrals (Neveu Prop.
VI-1-1; El Karoui App. A.2). -/
theorem condExp_iEssSup_ae_eq_of_bddAbove_integral [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X)
    (hbddInt : BddAbove (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    Integrable (iEssSup μ X) μ ∧
      μ[iEssSup μ X | m] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- Commutation of `condExp` with directed `iEssSup` under an `L¹` lower bound (Karatzas–Shreve App.
A §A.1). -/
theorem condExp_iEssSup_ae_eq_of_l1_lowerBound [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X)
    (hlow : ∃ W : α → ℝ, Integrable W μ ∧ ∀ i, W ≤ᵐ[μ] X i)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hintSup : Integrable (iEssSup μ X) μ) :
    (∀ i, Integrable (X i) μ) ∧
      μ[iEssSup μ X | m] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- Commutation of Bochner `condExp` with downward-directed `iEssInf`. -/
theorem condExp_iEssInf_ae_eq_of_bddBelow_integral [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X)
    (hbddInt : BddBelow (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    Integrable (iEssInf μ X) μ ∧
      μ[iEssInf μ X | m] =ᵐ[μ] iEssInf μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- Commutation of `TauCeti.IsRelativeCondExp` with directed `iEssSup`. -/
theorem isRelativeCondExp_iEssSup [SFinite μ] [Nonempty ι] (hm : m ≤ m0)
    {X g : ι → α → ℝ}
    (hσ : ∀ i, TauCeti.SigmaIntegrable m (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hσSup : TauCeti.SigmaIntegrable m (iEssSup μ X) μ)
    (hg : ∀ i, TauCeti.IsRelativeCondExp hm μ (X i) (g i))
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    TauCeti.IsRelativeCondExp hm μ (iEssSup μ X) (iEssSup μ g) := by
  sorry

end Layer4_2

/-! ### §4.3 Pasting stability of conditional expectations and dynamic programming (tower law) -/

section Layer4_3

variable {α ι : Type*} {m m₁ m₂ : MeasurableSpace α} [m0 : MeasurableSpace α] {μ : Measure α}

/-- `condLExp` preserves `m`-measurable pasting (El Karoui I.1.14). -/
theorem IsPasteClosedAE.condLExp (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    IsPasteClosedAE m μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Conditioned `m`-paste-closed `ℝ≥0∞` families are upward-directed. -/
theorem IsPasteClosedAE.directed_condLExp_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    Directed (· ≤ᵐ[μ] ·) (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Bochner `condExp` preserves `m`-measurable pasting (Neveu §VI-1; Karatzas–Shreve App. A §A.1).
-/
theorem IsPasteClosedAE.condExp (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    IsPasteClosedAE m μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- Conditioned `m`-paste-closed integrable real families are upward-directed. -/
theorem IsPasteClosedAE.directed_condExp_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    Directed (· ≤ᵐ[μ] ·) (fun i ↦ μ[X i | m]) := by
  sorry

/-- `condLExp` commutes `μ`-a.e. with `PasteTree.eval`. -/
theorem condLExp_pasteTree_eval_ae_eq (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (t : PasteTree m ι) :
    μ⁻[t.eval X | m] =ᵐ[μ] t.eval (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Bochner `condExp` commutes `μ`-a.e. with `PasteTree.eval`. -/
theorem condExp_pasteTree_eval_ae_eq (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (t : PasteTree m ι) :
    μ[t.eval X | m] =ᵐ[μ] t.eval (fun i ↦ μ[X i | m]) := by
  sorry

/-- Dynamic programming tower law for `condLExp` and `iEssSup` (El Karoui I.1.14). -/
theorem condLExp_iEssSup_condLExp_ae_eq [Nonempty ι]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0) [SigmaFinite (μ.trim (hm₁₂.trans hm₂))]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hpaste : IsPasteClosedAE m₂ μ X) :
    μ⁻[iEssSup μ (fun i ↦ μ⁻[X i | m₂]) | m₁] =ᵐ[μ] iEssSup μ (fun i ↦ μ⁻[X i | m₁]) := by
  sorry

/-- Dynamic programming tower law for Bochner `condExp` and `iEssSup` (Neveu §VI-1; Karatzas–Shreve
App. A §A.1). -/
theorem condExp_iEssSup_condExp_ae_eq [Nonempty ι]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0) [SigmaFinite (μ.trim (hm₁₂.trans hm₂))]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (hpaste : IsPasteClosedAE m₂ μ X)
    (hbddInt : BddAbove (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    Integrable (iEssSup μ (fun i ↦ μ[X i | m₂])) μ ∧
      μ[iEssSup μ (fun i ↦ μ[X i | m₂]) | m₁] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m₁]) := by
  sorry

/-- Pasting stability and directedness for `TauCeti.IsRelativeCondExp`. -/
theorem IsPasteClosedAE.isRelativeCondExp (hm : m ≤ m0) {X g : ι → α → ℝ}
    (hσ : ∀ i, TauCeti.SigmaIntegrable m (X i) μ)
    (hg : ∀ i, TauCeti.IsRelativeCondExp hm μ (X i) (g i))
    (hpaste : IsPasteClosedAE m μ X) :
    IsPasteClosedAE m μ g ∧ Directed (· ≤ᵐ[μ] ·) g := by
  sorry

/-- Dynamic programming tower law for `TauCeti.IsRelativeCondExp`. -/
theorem isRelativeCondExp_iEssSup_tower [SFinite μ] [Nonempty ι]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0) {X g₂ g₁ : ι → α → ℝ}
    (hσ₁ : ∀ i, TauCeti.SigmaIntegrable m₁ (X i) μ)
    (hg₂ : ∀ i, TauCeti.IsRelativeCondExp hm₂ μ (X i) (g₂ i))
    (hg₁ : ∀ i, TauCeti.IsRelativeCondExp (hm₁₂.trans hm₂) μ (X i) (g₁ i))
    (hpaste : IsPasteClosedAE m₂ μ X)
    (hbdd₂ : ∃ Y : α → ℝ, ∀ i, g₂ i ≤ᵐ[μ] Y)
    (hσSup : TauCeti.SigmaIntegrable m₁ (iEssSup μ g₂) μ) :
    TauCeti.IsRelativeCondExp (hm₁₂.trans hm₂) μ (iEssSup μ g₂) (iEssSup μ g₁) := by
  sorry

end Layer4_3

/-! ## Layer 5: Infinite-horizon discrete-time Snell envelope and optimal stopping -/

/-! ### §5.1 Stopping-time families, infinite-horizon Snell envelopes, and Bellman equation -/

section Layer5_1

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Stopping times of `𝓕` bounded in `[n, N]` for some deterministic `N : ℕ`. -/
abbrev BoundedStoppingTimeFrom (𝓕 : Filtration ℕ m0) (n : ℕ) :=
  {τ : Ω → WithTop ℕ //
    IsStoppingTime 𝓕 τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ ∃ N : ℕ, ∀ ω, τ ω ≤ (N : WithTop ℕ)}

/-- Constant stopping time `N ≥ n` in `BoundedStoppingTimeFrom 𝓕 n`. -/
def BoundedStoppingTimeFrom.const (𝓕 : Filtration ℕ m0) {n N : ℕ} (hnN : n ≤ N) :
    BoundedStoppingTimeFrom 𝓕 n :=
  ⟨fun _ ↦ (N : WithTop ℕ), isStoppingTime_const 𝓕 N,
    fun _ ↦ WithTop.coe_le_coe.mpr hnN, N, fun _ ↦ le_rfl⟩

/-- `BoundedStoppingTimeFrom 𝓕 n` is nonempty. -/
instance instNonemptyBoundedStoppingTimeFrom (𝓕 : Filtration ℕ m0) (n : ℕ) :
    Nonempty (BoundedStoppingTimeFrom 𝓕 n) :=
  ⟨BoundedStoppingTimeFrom.const 𝓕 le_rfl⟩

/-- Inclusion into `TauCeti.FiniteHorizonStoppingTime 𝓕`. -/
def BoundedStoppingTimeFrom.toFiniteHorizonStoppingTime {𝓕 : Filtration ℕ m0} {n : ℕ}
    (τ : BoundedStoppingTimeFrom 𝓕 n) : TauCeti.FiniteHorizonStoppingTime 𝓕 :=
  ⟨τ.1, τ.2.1, τ.2.2.2⟩

open scoped Classical in
/-- `𝓕 n`-measurable pasting of bounded stopping times. -/
def BoundedStoppingTimeFrom.paste {𝓕 : Filtration ℕ m0} {n : ℕ}
    (τ₁ τ₂ : BoundedStoppingTimeFrom 𝓕 n) {A : Set Ω} (hA : MeasurableSet[𝓕 n] A) :
    BoundedStoppingTimeFrom 𝓕 n :=
  have hA_mem (τ : BoundedStoppingTimeFrom 𝓕 n) : MeasurableSet[τ.2.1.measurableSpace] A :=
    (τ.2.1.measurableSet A).mpr ⟨le_iSup (fun t ↦ 𝓕 t) n A hA, fun k ↦ by
      rw [← Nat.cast_withTop]
      rcases lt_or_ge k n with hkn | hnk
      · have hempty : A ∩ {ω | τ.1 ω ≤ (k : WithTop ℕ)} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_le]
          intro _
          exact (WithTop.coe_lt_coe.mpr hkn).trans_le (τ.2.2.1 ω)
        rw [hempty]
        exact @MeasurableSet.empty _ (𝓕 k)
      · exact (𝓕.mono hnk A hA).inter (by simpa only [← Nat.cast_withTop] using τ.2.1 k)⟩
  ⟨A.piecewise τ₁.1 τ₂.1,
    τ₁.2.1.piecewise τ₂.2.1 (hA_mem τ₁) (hA_mem τ₂),
    fun ω ↦ by
      by_cases hω : ω ∈ A
      · simpa [Set.piecewise_eq_of_mem _ _ _ hω] using τ₁.2.2.1 ω
      · simpa [Set.piecewise_eq_of_notMem _ _ _ hω] using τ₂.2.2.1 ω,
    let ⟨N₁, hN₁⟩ := τ₁.2.2.2
    let ⟨N₂, hN₂⟩ := τ₂.2.2.2
    ⟨max N₁ N₂, fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]
        exact (hN₁ ω).trans (WithTop.coe_le_coe.mpr (le_max_left N₁ N₂))
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
        exact (hN₂ ω).trans (WithTop.coe_le_coe.mpr (le_max_right N₁ N₂))⟩⟩

/-- `μ`-a.s. finite stopping times `τ ≥ n`. -/
abbrev AFiniteStoppingTimeFrom (𝓕 : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :=
  {τ : Ω → WithTop ℕ //
    IsStoppingTime 𝓕 τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ ∀ᵐ ω ∂μ, τ ω < ⊤}

/-- Inclusion of bounded stopping times into `AFiniteStoppingTimeFrom 𝓕 μ n`. -/
def BoundedStoppingTimeFrom.toAFinite {𝓕 : Filtration ℕ m0} (μ : Measure Ω) {n : ℕ}
    (τ : BoundedStoppingTimeFrom 𝓕 n) : AFiniteStoppingTimeFrom 𝓕 μ n :=
  ⟨τ.1, τ.2.1, τ.2.2.1,
    let ⟨N, hN⟩ := τ.2.2.2
    ae_of_all μ fun ω ↦ (hN ω).trans_lt (WithTop.coe_lt_top N)⟩

/-- `AFiniteStoppingTimeFrom 𝓕 μ n` is nonempty. -/
instance instNonemptyAFiniteStoppingTimeFrom (𝓕 : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    Nonempty (AFiniteStoppingTimeFrom 𝓕 μ n) :=
  ⟨(BoundedStoppingTimeFrom.const 𝓕 le_rfl).toAFinite μ⟩

/-- Admissible `μ`-a.s. finite stopping times `τ ≥ n` with integrable `stoppedValue Y τ` (Ferguson
§3.1). -/
abbrev IntegrableStoppingTimeFrom (𝓕 : Filtration ℕ m0) (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :=
  {τ : Ω → WithTop ℕ //
    IsStoppingTime 𝓕 τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧
      (∀ᵐ ω ∂μ, τ ω < ⊤) ∧ Integrable (stoppedValue Y τ) μ}

/-- Inclusion of bounded stopping times into `IntegrableStoppingTimeFrom 𝓕 μ Y n`. -/
def BoundedStoppingTimeFrom.toIntegrable {𝓕 : Filtration ℕ m0} {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hint : ∀ k, Integrable (Y k) μ)
    (τ : BoundedStoppingTimeFrom 𝓕 n) : IntegrableStoppingTimeFrom 𝓕 μ Y n :=
  ⟨τ.1, τ.2.1, τ.2.2.1,
    let ⟨N, hN⟩ := τ.2.2.2
    ⟨ae_of_all μ fun ω ↦ (hN ω).trans_lt (WithTop.coe_lt_top N),
     integrable_stoppedValue ℕ τ.2.1 hint hN⟩⟩

/-- Infinite-horizon Snell envelope over `BoundedStoppingTimeFrom 𝓕 n` (Neveu §VI-1). -/
def snellEnvelopeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  iEssSup μ (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ μ[stoppedValue Y τ.1 | 𝓕 n])

/-- Infinite-horizon Snell envelope over `IntegrableStoppingTimeFrom 𝓕 μ Y n` (Ferguson §3.1). -/
def snellEnvelopeFin (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  iEssSup μ (fun τ : IntegrableStoppingTimeFrom 𝓕 μ Y n ↦ μ[stoppedValue Y τ.1 | 𝓕 n])

/-- `ℝ≥0∞`-valued infinite-horizon Snell envelope via `condLExp` (El Karoui I.1.15–1.19). -/
def snellEnvelopeENNReal (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ≥0∞) (n : ℕ) : Ω → ℝ≥0∞ :=
  iEssSup μ (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ μ⁻[stoppedValue Y τ.1 | 𝓕 n])

section Properties

variable {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}

/-- `snellEnvelopeInf μ 𝓕 Y` is `StronglyAdapted 𝓕`. -/
theorem stronglyAdapted_snellEnvelopeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) :
    StronglyAdapted 𝓕 (snellEnvelopeInf μ 𝓕 Y) :=
  fun n ↦ stronglyMeasurable_iEssSup_of_le (𝓕.le n) μ fun _ ↦ stronglyMeasurable_condExp

/-- `snellEnvelopeFin μ 𝓕 Y` is `StronglyAdapted 𝓕`. -/
theorem stronglyAdapted_snellEnvelopeFin (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) :
    StronglyAdapted 𝓕 (snellEnvelopeFin μ 𝓕 Y) :=
  fun n ↦ stronglyMeasurable_iEssSup_of_le (𝓕.le n) μ fun _ ↦ stronglyMeasurable_condExp

/-- `snellEnvelopeENNReal μ 𝓕 Y n` is `𝓕 n`-measurable. -/
theorem measurable_snellEnvelopeENNReal (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    Measurable[𝓕 n] (snellEnvelopeENNReal μ 𝓕 Y n) :=
  measurable_iEssSup_of_le (𝓕.le n) μ fun _ ↦ measurable_condLExp (𝓕 n) μ _

/-- Bellman equation for `snellEnvelopeENNReal` (El Karoui I.1.17). -/
theorem snellEnvelopeENNReal_bellman [SigmaFiniteFiltration μ 𝓕] {Y : ℕ → Ω → ℝ≥0∞}
    (hY : ∀ k, Measurable[𝓕 k] (Y k)) (n : ℕ) :
    snellEnvelopeENNReal μ 𝓕 Y n =ᵐ[μ] Y n ⊔ μ⁻[snellEnvelopeENNReal μ 𝓕 Y (n + 1) | 𝓕 n] := by
  sorry

/-- Least dominating `condLExp`-supermartingale property of `snellEnvelopeENNReal` (D&M B App.
I.22). -/
theorem snellEnvelopeENNReal_le_of_condLExp_supermartingale [SigmaFiniteFiltration μ 𝓕]
    {Y V : ℕ → Ω → ℝ≥0∞} (hY : ∀ k, Measurable[𝓕 k] (Y k))
    (hV_meas : ∀ k, Measurable[𝓕 k] (V k))
    (hV_super : ∀ k, μ⁻[V (k + 1) | 𝓕 k] ≤ᵐ[μ] V k)
    {n : ℕ} (hYV : ∀ k ≥ n, Y k ≤ᵐ[μ] V k) :
    snellEnvelopeENNReal μ 𝓕 Y n ≤ᵐ[μ] V n := by
  sorry

/-- Equality of `snellEnvelopeENNReal` over bounded and a.s.-finite stopping times. -/
theorem snellEnvelopeENNReal_ae_eq_iEssSup_afinite [SigmaFiniteFiltration μ 𝓕]
    {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ k, Measurable[𝓕 k] (Y k)) (n : ℕ) :
    snellEnvelopeENNReal μ 𝓕 Y n =ᵐ[μ]
      iEssSup μ (fun τ : AFiniteStoppingTimeFrom 𝓕 μ n ↦ μ⁻[stoppedValue Y τ.1 | 𝓕 n]) := by
  sorry

open scoped Classical in
/-- Stopping `Y` at a pasted stopping time pastes the stopped values. -/
theorem stoppedValue_boundedStoppingTimeFrom_paste {n : ℕ}
    (τ₁ τ₂ : BoundedStoppingTimeFrom 𝓕 n) {A : Set Ω} (hA : MeasurableSet[𝓕 n] A) :
    stoppedValue Y (τ₁.paste τ₂ hA).1 = A.piecewise (stoppedValue Y τ₁.1) (stoppedValue Y τ₂.1) := by
  ext ω
  by_cases hω : ω ∈ A
  · simp [BoundedStoppingTimeFrom.paste, stoppedValue, Set.piecewise_eq_of_mem _ _ _ hω]
  · simp [BoundedStoppingTimeFrom.paste, stoppedValue, Set.piecewise_eq_of_notMem _ _ _ hω]

/-- Stopped rewards over `BoundedStoppingTimeFrom 𝓕 n` are `𝓕 n`-paste-closed. -/
theorem isPasteClosedAE_stoppedValue_boundedStoppingTimeFrom (μ : Measure Ω)
    (𝓕 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (n : ℕ) :
    IsPasteClosedAE (𝓕 n) μ (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ stoppedValue Y τ.1) :=
  fun τ₁ τ₂ _ hA ↦
    ⟨τ₁.paste τ₂ hA, by dsimp only; rw [stoppedValue_boundedStoppingTimeFrom_paste]⟩

/-- Conditional expected rewards over `BoundedStoppingTimeFrom 𝓕 n` are upward-directed (D&M B App.
I.22). -/
theorem directed_condExp_boundedStoppingTimeFrom [SigmaFiniteFiltration μ 𝓕]
    (hint : ∀ k, Integrable (Y k) μ) (n : ℕ) :
    Directed (· ≤ᵐ[μ] ·)
      (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ μ[stoppedValue Y τ.1 | 𝓕 n]) := by
  sorry

/-- Integrability and expectation identity for `snellEnvelopeInf` (Neveu Prop. VI-1-1). -/
theorem integrable_and_integral_snellEnvelopeInf [SigmaFiniteFiltration μ 𝓕]
    (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    Integrable (snellEnvelopeInf μ 𝓕 Y n) μ ∧
      ∫ ω, snellEnvelopeInf μ 𝓕 Y n ω ∂μ =
        ⨆ τ : BoundedStoppingTimeFrom 𝓕 n, ∫ ω, stoppedValue Y τ.1 ω ∂μ := by
  sorry

/-- `snellEnvelopeInf μ 𝓕 Y` dominates `Y` `μ`-a.e. -/
theorem le_snellEnvelopeInf_ae [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    Y n ≤ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n := by
  sorry

/-- `snellEnvelopeInf μ 𝓕 Y` is a supermartingale (Neveu Prop. VI-1-2; Föllmer–Schied §§6.1–6.2). -/
theorem supermartingale_snellEnvelopeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ)) :
    Supermartingale (snellEnvelopeInf μ 𝓕 Y) 𝓕 μ := by
  sorry

/-- Least dominating supermartingale characterization of `snellEnvelopeInf` (Neveu Prop. VI-1-2; D&M
B App. I.22). -/
theorem snellEnvelopeInf_le_of_supermartingale [SigmaFiniteFiltration μ 𝓕]
    (hint : ∀ k, Integrable (Y k) μ) {V : ℕ → Ω → ℝ} (hV : Supermartingale V 𝓕 μ)
    {n : ℕ} (hYV : ∀ k ≥ n, Y k ≤ᵐ[μ] V k) :
    snellEnvelopeInf μ 𝓕 Y n ≤ᵐ[μ] V n := by
  sorry

/-- Infinite-horizon Wald–Bellman equation `Z_n =ᵐ Y_n ⊔ μ[Z_{n+1} | 𝓕_n]` (Neveu Prop. VI-1-2). -/
theorem snellEnvelopeInf_ae_eq_sup_condExp [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    snellEnvelopeInf μ 𝓕 Y n =ᵐ[μ] Y n ⊔ μ[snellEnvelopeInf μ 𝓕 Y (n + 1) | 𝓕 n] := by
  sorry

/-- `TauCeti.snellEnvelope` is nondecreasing in the horizon `N`. -/
theorem snellEnvelope_mono_horizon [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    {n N₁ N₂ : ℕ} (hn : n ≤ N₁) (hN : N₁ ≤ N₂) :
    TauCeti.snellEnvelope μ 𝓕 Y N₁ n ≤ᵐ[μ] TauCeti.snellEnvelope μ 𝓕 Y N₂ n := by
  sorry

/-- Monotone a.e. convergence of `TauCeti.snellEnvelope` to `snellEnvelopeInf` (Neveu Prop. VI-1-2).
-/
theorem ae_tendsto_snellEnvelope_snellEnvelopeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ TauCeti.snellEnvelope μ 𝓕 Y N n ω) atTop
      (𝓝 (snellEnvelopeInf μ 𝓕 Y n ω)) := by
  sorry

/-- `L¹` convergence of `TauCeti.snellEnvelope` to `snellEnvelopeInf` (Neveu Prop. VI-1-2). -/
theorem tendsto_eLpNorm_one_snellEnvelope_snellEnvelopeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    Tendsto
      (fun N ↦ eLpNorm (TauCeti.snellEnvelope μ 𝓕 Y N n - snellEnvelopeInf μ 𝓕 Y n) 1 μ)
      atTop (𝓝 0) := by
  sorry

/-- Agreement with `TauCeti.snellEnvelope` when `Y` is stationary from `N₀`. -/
theorem snellEnvelopeInf_ae_eq_snellEnvelope_of_stationary [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    {N₀ : ℕ} (hstat : ∀ k ≥ N₀, Y k =ᵐ[μ] Y N₀) {n : ℕ} (hn : n ≤ N₀) :
    snellEnvelopeInf μ 𝓕 Y n =ᵐ[μ] TauCeti.snellEnvelope μ 𝓕 Y N₀ n := by
  sorry

/-- An integrable envelope `|Y k| ≤ᵐ G` implies `TauCeti.IsClassD`. -/
theorem isClassD_of_ae_abs_le [IsFiniteMeasure μ] (hY : StronglyAdapted 𝓕 Y)
    {G : Ω → ℝ} (hG : Integrable G μ) (hdom : ∀ k, ∀ᵐ ω ∂μ, |Y k ω| ≤ G ω) :
    TauCeti.IsClassD Y 𝓕 μ := by
  sorry

/-- Class `(D)` extends uniform integrability to `AFiniteStoppingTimeFrom 𝓕 μ n` (D&M B App. I.22).
-/
theorem IsClassD.uniformIntegrable_afiniteStoppingTimeFrom [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) (n : ℕ) :
    UniformIntegrable
      (fun τ : AFiniteStoppingTimeFrom 𝓕 μ n ↦ stoppedValue Y τ.1) 1 μ ∧
    UniformIntegrable
      (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦
        stoppedValue Y (BoundedStoppingTimeFrom.toFiniteHorizonStoppingTime τ).1) 1 μ ∧
    BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ) := by
  sorry

/-- `snellEnvelopeInf ≤ᵐ snellEnvelopeFin` when `IntegrableStoppingTimeFrom` is bounded above. -/
theorem snellEnvelopeInf_ae_le_snellEnvelopeFin [SFinite μ]
    (hint : ∀ k, Integrable (Y k) μ) (n : ℕ)
    (hbdd : ∃ W : Ω → ℝ, ∀ τ : IntegrableStoppingTimeFrom 𝓕 μ Y n,
      μ[stoppedValue Y τ.1 | 𝓕 n] ≤ᵐ[μ] W) :
    (∀ τ : BoundedStoppingTimeFrom 𝓕 n, (τ.toIntegrable hint).1 = τ.1) ∧
      snellEnvelopeInf μ 𝓕 Y n ≤ᵐ[μ] snellEnvelopeFin μ 𝓕 Y n := by
  sorry

/-- Equality `snellEnvelopeFin =ᵐ snellEnvelopeInf` under `TauCeti.IsClassD`. -/
theorem snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_isClassD [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) (n : ℕ) :
    (∀ τ : AFiniteStoppingTimeFrom 𝓕 μ n, Integrable (stoppedValue Y τ.1) μ) ∧
      snellEnvelopeFin μ 𝓕 Y n =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n := by
  sorry

/-- Equality `snellEnvelopeFin =ᵐ snellEnvelopeInf` under an `L¹` lower bound. -/
theorem snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_l1_lowerBound [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hlow : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, W ≤ᵐ[μ] Y k)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    (∀ τ : AFiniteStoppingTimeFrom 𝓕 μ n,
      Integrable (stoppedValue Y τ.1) μ ∧
        μ[stoppedValue Y τ.1 | 𝓕 n] ≤ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n) ∧
      snellEnvelopeFin μ 𝓕 Y n =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n := by
  sorry

end Properties

end Layer5_1

/-! ### §5.2 Doob decomposition, stopped martingale property, and `ε`-optimal stopping times -/

section Layer5_2

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Predictable Doob compensator `A` in `Z = M - A` (`predictablePart (-Z)`). -/
def snellCompensator (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  predictablePart (-snellEnvelopeInf μ 𝓕 Y) 𝓕 μ

/-- Martingale component `M = Z + A` in the Doob decomposition of `snellEnvelopeInf`. -/
def snellMartingale (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  snellEnvelopeInf μ 𝓕 Y + snellCompensator μ 𝓕 Y

/-- `ε`-optimal hitting time `inf {k ≥ n : Z_k - Y_k ≤ ε}` (Neveu Prop. VI-1-3). -/
def epsOptimalStoppingTime (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (ε : ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellEnvelopeInf μ 𝓕 Y k ω - Y k ω) (Set.Iic ε) n

/-- First meeting time `τ_n^* = inf {k ≥ n : Z_k - Y_k ≤ 0}` for `snellEnvelopeInf`. -/
def optimalStoppingTimeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellEnvelopeInf μ 𝓕 Y k ω - Y k ω) (Set.Iic 0) n

/-- First meeting time for `snellEnvelopeFin`. -/
def optimalStoppingTimeFin (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellEnvelopeFin μ 𝓕 Y k ω - Y k ω) (Set.Iic 0) n

/-- Greatest optimal stopping time `ν_n^* = inf {k ≥ n : A_{k+1} - A_k > 0}` (Peskir–Shiryaev Ch. I
§1.1 Thm. 1.4). -/
def greatestOptimalStoppingTimeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellCompensator μ 𝓕 Y (k + 1) ω - snellCompensator μ 𝓕 Y k ω)
    (Set.Ioi 0) n

section Properties

variable {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}

/-- `epsOptimalStoppingTime μ 𝓕 Y ε n` is a stopping time. -/
theorem isStoppingTime_epsOptimalStoppingTime (hY : StronglyAdapted 𝓕 Y) (ε : ℝ) (n : ℕ) :
    IsStoppingTime 𝓕 (epsOptimalStoppingTime μ 𝓕 Y ε n) := by
  sorry

/-- `optimalStoppingTimeInf μ 𝓕 Y n` is a stopping time. -/
theorem isStoppingTime_optimalStoppingTimeInf (hY : StronglyAdapted 𝓕 Y) (n : ℕ) :
    IsStoppingTime 𝓕 (optimalStoppingTimeInf μ 𝓕 Y n) :=
  isStoppingTime_epsOptimalStoppingTime hY 0 n

/-- `optimalStoppingTimeFin μ 𝓕 Y n` is a stopping time. -/
theorem isStoppingTime_optimalStoppingTimeFin (hY : StronglyAdapted 𝓕 Y) (n : ℕ) :
    IsStoppingTime 𝓕 (optimalStoppingTimeFin μ 𝓕 Y n) := by
  sorry

/-- `greatestOptimalStoppingTimeInf μ 𝓕 Y n` is a stopping time. -/
theorem isStoppingTime_greatestOptimalStoppingTimeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :
    IsStoppingTime 𝓕 (greatestOptimalStoppingTimeInf μ 𝓕 Y n) := by
  sorry

/-- `optimalStoppingTimeInf` agrees `μ`-a.e. with hitting `{0}`. -/
theorem optimalStoppingTimeInf_ae_eq_hittingAfter_zero [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    optimalStoppingTimeInf μ 𝓕 Y n =ᵐ[μ]
      hittingAfter (fun k ω ↦ snellEnvelopeInf μ 𝓕 Y k ω - Y k ω) {0} n := by
  sorry

/-- `epsOptimalStoppingTime` is antitone in `ε`. -/
theorem epsOptimalStoppingTime_anti {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (n : ℕ) (ω : Ω) :
    epsOptimalStoppingTime μ 𝓕 Y ε₂ n ω ≤ epsOptimalStoppingTime μ 𝓕 Y ε₁ n ω := by
  sorry

/-- Doob decomposition `Z = M - A` of `snellEnvelopeInf` (Neveu Prop. VI-1-3). -/
theorem doob_decomposition_snellEnvelopeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ)) :
    snellCompensator μ 𝓕 Y 0 = 0 ∧
      IsStronglyPredictable 𝓕 (snellCompensator μ 𝓕 Y) ∧
      (∀ᵐ ω ∂μ, Monotone (snellCompensator μ 𝓕 Y · ω)) ∧
      Martingale (snellMartingale μ 𝓕 Y) 𝓕 μ ∧
      snellEnvelopeInf μ 𝓕 Y = snellMartingale μ 𝓕 Y - snellCompensator μ 𝓕 Y := by
  sorry

/-- Complementary slackness `A_{k+1} = A_k` a.e. on `{k < τ_n^*}` (Neveu Prop. VI-1-3). -/
theorem snellCompensator_succ_ae_eq_of_lt_optimalStoppingTimeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {n k : ℕ} (hnk : n ≤ k) :
    ∀ᵐ ω ∂μ, (k : WithTop ℕ) < optimalStoppingTimeInf μ 𝓕 Y n ω →
      snellCompensator μ 𝓕 Y (k + 1) ω = snellCompensator μ 𝓕 Y k ω := by
  sorry

/-- Ordering `optimalStoppingTimeInf ≤ᵐ greatestOptimalStoppingTimeInf`. -/
theorem optimalStoppingTimeInf_ae_le_greatestOptimalStoppingTimeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    optimalStoppingTimeInf μ 𝓕 Y n ≤ᵐ[μ] greatestOptimalStoppingTimeInf μ 𝓕 Y n := by
  sorry

/-- Stopped martingale property of `Z^{τ_n^*}` (Neveu Prop. VI-1-3; Shiryaev Ch. 2 §2.2). -/
theorem condExp_stoppedProcess_snellEnvelopeInf_optimalStoppingTimeInf [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {n k₁ k₂ : ℕ} (hnk : n ≤ k₁) (hk : k₁ ≤ k₂) :
    μ[stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (optimalStoppingTimeInf μ 𝓕 Y n) k₂ | 𝓕 k₁] =ᵐ[μ]
      stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (optimalStoppingTimeInf μ 𝓕 Y n) k₁ := by
  sorry

/-- Stopped martingale property of `Z^{τ_n^ε}` for `ε ≥ 0`. -/
theorem condExp_stoppedProcess_snellEnvelopeInf_epsOptimalStoppingTime [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {ε : ℝ} (hε : 0 ≤ ε) {n k₁ k₂ : ℕ} (hnk : n ≤ k₁) (hk : k₁ ≤ k₂) :
    μ[stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (epsOptimalStoppingTime μ 𝓕 Y ε n) k₂ | 𝓕 k₁] =ᵐ[μ]
      stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (epsOptimalStoppingTime μ 𝓕 Y ε n) k₁ := by
  sorry

/-- Almost-sure finiteness of `τ_n^ε` (`ε > 0`) without class `(D)` (Neveu Prop. VI-1-3). -/
theorem epsOptimalStoppingTime_ae_lt_top [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᵐ ω ∂μ, epsOptimalStoppingTime μ 𝓕 Y ε n ω < ⊤ := by
  sorry

/-- Inheritance of `TauCeti.IsClassD` by `snellEnvelopeInf` (Neveu Prop. VI-1-4; D&M B App. I.22).
-/
theorem IsClassD.snellEnvelopeInf [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) :
    TauCeti.IsClassD (TauCetiRoadmap.EssentialSupremumAndL0Lattice.snellEnvelopeInf μ 𝓕 Y) 𝓕 μ := by
  sorry

/-- `ε`-optimality of `τ_n^ε` under `TauCeti.IsClassD` (Neveu Prop. VI-1-4). -/
theorem sub_eps_le_condExp_stoppedValue_epsOptimalStoppingTime [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Integrable (stoppedValue Y (epsOptimalStoppingTime μ 𝓕 Y ε n)) μ ∧
      snellEnvelopeInf μ 𝓕 Y n - (fun _ ↦ ε) ≤ᵐ[μ]
        μ[stoppedValue Y (epsOptimalStoppingTime μ 𝓕 Y ε n) | 𝓕 n] := by
  sorry

end Properties

end Layer5_2

/-! ### §5.3 Infinite-horizon optimal stopping theorems (Neveu, Ferguson, and OSLA) -/

section Layer5_3

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Almost-sure and `L¹` limit `Z_∞` of `snellEnvelopeInf` via `Filtration.limitProcess`. -/
def snellLimit (μ : Measure Ω) (𝓕 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) : Ω → ℝ :=
  -𝓕.limitProcess (-snellEnvelopeInf μ 𝓕 Y) μ

/-- Extended stopped value taking `u_top ω` on `{τ ω = ⊤}`. -/
def stoppedValueWithTop {β : Type*} (u : ℕ → Ω → β) (u_top : Ω → β)
    (τ : Ω → WithTop ℕ) (ω : Ω) : β :=
  (τ ω).recTopCoe (u_top ω) (fun k ↦ u k ω)

/-- `limsup`-extended stopped value `(Filter.limsup (Y k : EReal) atTop).toReal` on `{τ = ⊤}`. -/
def extendedStoppedValue (Y : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) : Ω → ℝ :=
  stoppedValueWithTop Y (fun ω ↦ (Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop).toReal) τ

/-- Monotone case: one-step stopping sets `{μ[Y (k + 1) | 𝓕 k] ≤ Y k}` are nested a.s. (Ferguson
§5.2; CRS §3.5). -/
def IsMonotoneStoppingCase (μ : Measure Ω) (𝓕 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ k, ∀ᵐ ω ∂μ, μ[Y (k + 1) | 𝓕 k] ω ≤ Y k ω → μ[Y (k + 2) | 𝓕 (k + 1)] ω ≤ Y (k + 1) ω

/-- One-step look-ahead stopping rule `inf {k ≥ n : μ[Y (k + 1) | 𝓕 k] ≤ Y k}` (Ferguson §5.2; CRS
§3.5). -/
def oslaStoppingTime (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ μ[Y (k + 1) | 𝓕 k] ω - Y k ω) (Set.Iic 0) n

section Properties

variable {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}

/-- A.s. and `L¹` convergence of `snellEnvelopeInf` to `snellLimit` under class `(D)`. -/
theorem tendsto_snellEnvelopeInf_snellLimit [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) :
    Integrable (snellLimit μ 𝓕 Y) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ snellEnvelopeInf μ 𝓕 Y k ω) atTop
        (𝓝 (snellLimit μ 𝓕 Y ω))) ∧
      Tendsto (fun k ↦ eLpNorm (snellEnvelopeInf μ 𝓕 Y k - snellLimit μ 𝓕 Y) 1 μ)
        atTop (𝓝 0) := by
  sorry

/-- Pointwise monotone convergence `τ_n^{ε_m} ↑ τ_n^*` as `ε_m ↓ 0`. -/
theorem tendsto_epsOptimalStoppingTime_optimalStoppingTimeInf {ε : ℕ → ℝ}
    (hanti : Antitone ε) (hpos : ∀ m, 0 < ε m) (htend : Tendsto ε atTop (𝓝 0))
    (n : ℕ) (ω : Ω) :
    Tendsto (fun m ↦ epsOptimalStoppingTime μ 𝓕 Y (ε m) n ω) atTop
      (𝓝 (optimalStoppingTimeInf μ 𝓕 Y n ω)) := by
  sorry

/-- Neveu's extended optimal stopping theorem for `τ_n^*` (Neveu Thm. VI-2-1; Peskir–Shiryaev Ch. I
§1.1 Thm. 1.2). -/
theorem condExp_stoppedValueWithTop_optimalStoppingTimeInf [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) {Y_top : Ω → ℝ}
    (hYtop_meas : StronglyMeasurable[⨆ k, 𝓕 k] Y_top) (hYtop_int : Integrable Y_top μ)
    (husc : ∀ᵐ ω ∂μ,
      Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop ≤ (Y_top ω : EReal))
    (hle_lim : Y_top ≤ᵐ[μ] snellLimit μ 𝓕 Y) (n : ℕ) :
    Integrable (stoppedValueWithTop Y Y_top (optimalStoppingTimeInf μ 𝓕 Y n)) μ ∧
      μ[stoppedValueWithTop Y Y_top (optimalStoppingTimeInf μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
        snellEnvelopeInf μ 𝓕 Y n := by
  sorry

/-- Global optimality of `τ_0^*` over all `WithTop ℕ` stopping times (Neveu Thm. VI-2-1). -/
theorem isGreatest_integral_stoppedValueWithTop [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) {Y_top : Ω → ℝ}
    (hYtop_meas : StronglyMeasurable[⨆ k, 𝓕 k] Y_top) (hYtop_int : Integrable Y_top μ)
    (husc : ∀ᵐ ω ∂μ,
      Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop ≤ (Y_top ω : EReal))
    (hle_lim : Y_top ≤ᵐ[μ] snellLimit μ 𝓕 Y) :
    IsGreatest
      {x : ℝ | ∃ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ ∧
        Integrable (stoppedValueWithTop Y Y_top τ) μ ∧
        ∫ ω, stoppedValueWithTop Y Y_top τ ω ∂μ = x}
      (∫ ω, snellEnvelopeInf μ 𝓕 Y 0 ω ∂μ) := by
  sorry

/-- `L¹`-dominated specialization via `extendedStoppedValue` (Neveu Thm. VI-2-1). -/
theorem tendsto_snellEnvelopeInf_and_optimal_extendedStoppedValue [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) {G : Ω → ℝ} (hG : Integrable G μ)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, |Y k ω| ≤ G ω) (n : ℕ) :
    snellLimit μ 𝓕 Y =ᵐ[μ]
        (fun ω ↦ (Filter.limsup (fun m ↦ (Y m ω : EReal)) atTop).toReal) ∧
      (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ → (∀ ω, (n : WithTop ℕ) ≤ τ ω) →
        μ[extendedStoppedValue Y τ | 𝓕 n] ≤ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n) ∧
      μ[extendedStoppedValue Y (optimalStoppingTimeInf μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
        snellEnvelopeInf μ 𝓕 Y n := by
  sorry

/-- Martingale/hitting criterion for optimal a.s.-finite stopping times (Neveu Prop. VI-2-6). -/
theorem isOptimal_afiniteStoppingTime_iff [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ)
    (τ : AFiniteStoppingTimeFrom 𝓕 μ 0) :
    ∫ ω, stoppedValue Y τ.1 ω ∂μ = ∫ ω, snellEnvelopeInf μ 𝓕 Y 0 ω ∂μ ↔
      stoppedValue Y τ.1 =ᵐ[μ] stoppedValue (snellEnvelopeInf μ 𝓕 Y) τ.1 ∧
        Martingale (stoppedProcess (snellEnvelopeInf μ 𝓕 Y) τ.1) 𝓕 μ := by
  sorry

/-- Existence and minimality of a.s.-finite optimal stopping times under class `(D)` (Neveu Prop.
VI-2-3). -/
theorem exists_afinite_optimal_iff_optimalStoppingTimeInf [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) (n : ℕ) :
    ((∃ σ : AFiniteStoppingTimeFrom 𝓕 μ n,
        μ[stoppedValue Y σ.1 | 𝓕 n] =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n) ↔
      ∀ᵐ ω ∂μ, optimalStoppingTimeInf μ 𝓕 Y n ω < ⊤) ∧
    ((∀ᵐ ω ∂μ, optimalStoppingTimeInf μ 𝓕 Y n ω < ⊤) →
      μ[stoppedValue Y (optimalStoppingTimeInf μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
        snellEnvelopeInf μ 𝓕 Y n) ∧
    ∀ σ : AFiniteStoppingTimeFrom 𝓕 μ n,
      μ[stoppedValue Y σ.1 | 𝓕 n] =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n →
      optimalStoppingTimeInf μ 𝓕 Y n ≤ᵐ[μ] σ.1 := by
  sorry

/-- Supermartingale and Bellman theorem for `snellEnvelopeFin` under A1 (Ferguson §3.2 Thm. 2). -/
theorem supermartingale_and_bellman_snellEnvelopeFin_of_upperBound [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hup : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, Y k ≤ᵐ[μ] W) :
    Supermartingale (snellEnvelopeFin μ 𝓕 Y) 𝓕 μ ∧
      (∀ n, Y n ≤ᵐ[μ] snellEnvelopeFin μ 𝓕 Y n) ∧
      ∀ n, snellEnvelopeFin μ 𝓕 Y n =ᵐ[μ] Y n ⊔ μ[snellEnvelopeFin μ 𝓕 Y (n + 1) | 𝓕 n] := by
  sorry

/-- Finite-time optimality of `optimalStoppingTimeFin` under A1 + A2 (Ferguson §3.2 Thm. 3; Shiryaev
Ch. 2 §2.2 Thm. 2.2). -/
theorem optimalStoppingTimeFin_optimal_of_upperBound_tendsto_atBot [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hup : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, Y k ≤ᵐ[μ] W)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Y k ω) atTop atBot) (n : ℕ) :
    (∀ᵐ ω ∂μ, optimalStoppingTimeFin μ 𝓕 Y n ω < ⊤) ∧
      Integrable (stoppedValue Y (optimalStoppingTimeFin μ 𝓕 Y n)) μ ∧
      μ[stoppedValue Y (optimalStoppingTimeFin μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
        snellEnvelopeFin μ 𝓕 Y n := by
  sorry

/-- Global value of optimal stopping in Ferguson's A1 + A2 regime (Ferguson §3.2 Thm. 3). -/
theorem isGreatest_integral_stoppedValue_of_upperBound_tendsto_atBot [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hup : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, Y k ≤ᵐ[μ] W)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Y k ω) atTop atBot) :
    IsGreatest
      {x : ℝ | ∃ τ : IntegrableStoppingTimeFrom 𝓕 μ Y 0,
        ∫ ω, stoppedValue Y τ.1 ω ∂μ = x}
      (∫ ω, snellEnvelopeFin μ 𝓕 Y 0 ω ∂μ) := by
  sorry

/-- Optimality and maximality of the greatest optimal stopping time `ν_n^*` (Peskir–Shiryaev Ch. I
§1.1 Thm. 1.4). -/
theorem condExp_stoppedValueWithTop_greatestOptimalStoppingTimeInf [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) {Y_top : Ω → ℝ}
    (hYtop_meas : StronglyMeasurable[⨆ k, 𝓕 k] Y_top) (hYtop_int : Integrable Y_top μ)
    (husc : ∀ᵐ ω ∂μ,
      Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop ≤ (Y_top ω : EReal))
    (hle_lim : Y_top ≤ᵐ[μ] snellLimit μ 𝓕 Y) (n : ℕ) :
    Integrable (stoppedValueWithTop Y Y_top (greatestOptimalStoppingTimeInf μ 𝓕 Y n)) μ ∧
      μ[stoppedValueWithTop Y Y_top (greatestOptimalStoppingTimeInf μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
        snellEnvelopeInf μ 𝓕 Y n ∧
      (∀ σ : Ω → WithTop ℕ, IsStoppingTime 𝓕 σ → (∀ ω, (n : WithTop ℕ) ≤ σ ω) →
        Integrable (stoppedValueWithTop Y Y_top σ) μ →
        μ[stoppedValueWithTop Y Y_top σ | 𝓕 n] =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n →
        σ ≤ᵐ[μ] greatestOptimalStoppingTimeInf μ 𝓕 Y n) ∧
      ((∀ᵐ ω ∂μ, greatestOptimalStoppingTimeInf μ 𝓕 Y n ω < ⊤) →
        μ[stoppedValue Y (greatestOptimalStoppingTimeInf μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
          snellEnvelopeInf μ 𝓕 Y n) := by
  sorry

/-- `oslaStoppingTime μ 𝓕 Y n` is a stopping time. -/
theorem isStoppingTime_oslaStoppingTime (hY : StronglyAdapted 𝓕 Y) (n : ℕ) :
    IsStoppingTime 𝓕 (oslaStoppingTime μ 𝓕 Y n) := by
  sorry

/-- Finite-horizon OSLA theorem in the monotone case (Ferguson §5.2; CRS §3.5). -/
theorem oslaStoppingTime_finiteHorizon [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hmono : IsMonotoneStoppingCase μ 𝓕 Y) {n N : ℕ} (hnN : n ≤ N) :
    TauCeti.optimalStoppingTime μ 𝓕 Y N n =ᵐ[μ]
      fun ω ↦ oslaStoppingTime μ 𝓕 Y n ω ⊓ (N : WithTop ℕ) := by
  sorry

/-- Infinite-horizon OSLA optimality over bounded stopping times under vanishing positive tail (CRS
§3.5). -/
theorem oslaStoppingTime_optimal_bounded [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hmono : IsMonotoneStoppingCase μ 𝓕 Y) (n : ℕ)
    (hfin : ∀ᵐ ω ∂μ, oslaStoppingTime μ 𝓕 Y n ω < ⊤)
    (hint_osla : Integrable (stoppedValue Y (oslaStoppingTime μ 𝓕 Y n)) μ)
    (htail : Filter.liminf
      (fun N : ℕ ↦ ∫⁻ ω in {ω | (N : WithTop ℕ) < oslaStoppingTime μ 𝓕 Y n ω},
        ENNReal.ofReal (Y N ω) ∂μ) atTop = 0) :
    ∀ τ : BoundedStoppingTimeFrom 𝓕 n,
      ∫ ω, stoppedValue Y τ.1 ω ∂μ ≤ ∫ ω, stoppedValue Y (oslaStoppingTime μ 𝓕 Y n) ω ∂μ := by
  sorry

/-- Infinite-horizon OSLA optimality under `TauCeti.IsClassD` in the monotone case (Ferguson §5.2;
CRS §3.5). -/
theorem oslaStoppingTime_optimal_of_isClassD [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ)
    (hmono : IsMonotoneStoppingCase μ 𝓕 Y) (n : ℕ) :
    oslaStoppingTime μ 𝓕 Y n =ᵐ[μ] optimalStoppingTimeInf μ 𝓕 Y n ∧
      ((∀ᵐ ω ∂μ, oslaStoppingTime μ 𝓕 Y n ω < ⊤) →
        μ[stoppedValue Y (oslaStoppingTime μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n ∧
          μ[stoppedValue Y (oslaStoppingTime μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
            snellEnvelopeFin μ 𝓕 Y n) := by
  sorry

end Properties

end Layer5_3

end TauCetiRoadmap.EssentialSupremumAndL0Lattice

end

end
