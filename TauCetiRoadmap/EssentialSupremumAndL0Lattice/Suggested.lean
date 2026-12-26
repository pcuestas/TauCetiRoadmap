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

The file follows the five layers of `README.md`:

* **Layer 1 (`§§1.1–1.3`)**: essential supremum and infimum of arbitrary (possibly uncountable)
  families of random variables on a `σ`-finite measure space (`IsEssSup`, `IsEssInf`, `iEssSup`,
  `iEssInf`), countable realizing subfamilies, sub-`σ`-algebra measurability preservation,
  interchange with Mathlib's single-function scalar `MeasureTheory.essSup`, and algebraic/casting
  identities across `ℝ≥0∞`, `EReal`, and `ℝ`.
* **Layer 2 (`§§2.1–2.3`)**: scoped `CompleteLattice` instances on `α →ₘ[μ] ℝ≥0∞`,
  `α →ₘ[μ] EReal`, `TauCeti.L0 ℝ≥0∞ μ`, and `TauCeti.L0 EReal μ` (via `completeLatticeOfOrderIso`
  and `orderIsoL0AEEqFun`), frame/coframe distributivity, scoped `ConditionallyCompleteLattice`
  (Dedekind completeness) instances on `α →ₘ[μ] ℝ`, `TauCeti.L0 ℝ μ` (with order-metric
  convergence), and `MeasureTheory.Lp ℝ p μ` (including `Lp ℝ ∞ μ`), all extending the existing
  library `Lattice` instances definitionally with zero diamonds.
* **Layer 3 (`§§3.1–3.3`)**: monotone and antitone realizing sequences for `μ`-a.e. directed
  families (including convergence in measure and in `TauCeti.L0`), `m`-measurable pasting
  (`IsPasteClosedAE`), the binary pasting hull (`PasteTree`), finite-supremum closure
  (`finsetSupClosure`), Lebesgue and Bochner monotone convergence, uncountable directed-net Fatou
  (`essLiminf`, `essLimsup`), and dominated convergence.
* **Layer 4 (`§§4.1–4.3`)**: sequential and indicator foundations for `MeasureTheory.condLExp`,
  general conditional expectation inequalities and exact commutation for upward-directed families
  (`MeasureTheory.condLExp`, `ProbabilityTheory.condExpKernel`, `MeasureTheory.condExp`, and
  `TauCeti.IsRelativeCondExp`), pasting stability of conditional expectations, and the dynamic
  programming (iterated tower) principle for essential suprema.
* **Layer 5 (`§§5.1–5.3`)**: infinite-horizon discrete-time Snell envelopes over bounded and
  integrable a.s.-finite stopping times (`snellEnvelopeInf`, `snellEnvelopeFin`), monotone
  approximation by Tau Ceti's finite-horizon `TauCeti.snellEnvelope`, the Bellman equation, Doob
  decomposition (`snellCompensator`, `snellMartingale`), inheritance of `TauCeti.IsClassD`,
  `ε`-optimal stopping times, Neveu's optimality criteria and extended optimal stopping theorem
  under upper semicontinuity at `∞`, and Ferguson's finite-time optimal stopping under integrable
  upper majorants and decay at `∞`.

All definitions, structures, inductive types, abbreviations, and typeclass instances carry real
bodies with zero `sorry`; target theorems carry `sorry`.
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

/-- `M` is an essential supremum of the family `X : ι → α → β` with respect to `μ`: `M` is
`μ`-almost everywhere measurable, dominates each `X i` `μ`-almost everywhere, and is `μ`-almost
everywhere at most every `μ`-almost everywhere measurable upper bound of the family. -/
def IsEssSup [MeasurableSpace β] [Preorder β]
    (μ : Measure α) (X : ι → α → β) (M : α → β) : Prop :=
  AEMeasurable M μ ∧ (∀ i, X i ≤ᵐ[μ] M) ∧
    ∀ Z : α → β, AEMeasurable Z μ → (∀ i, X i ≤ᵐ[μ] Z) → M ≤ᵐ[μ] Z

/-- `M` is an essential infimum of the family `X : ι → α → β` with respect to `μ`: `M` is
`μ`-almost everywhere measurable, is `μ`-almost everywhere below each `X i`, and dominates
`μ`-almost everywhere every `μ`-almost everywhere measurable lower bound of the family. -/
def IsEssInf [MeasurableSpace β] [Preorder β]
    (μ : Measure α) (X : ι → α → β) (M : α → β) : Prop :=
  AEMeasurable M μ ∧ (∀ i, M ≤ᵐ[μ] X i) ∧
    ∀ Z : α → β, AEMeasurable Z μ → (∀ i, Z ≤ᵐ[μ] X i) → Z ≤ᵐ[μ] M

/-- Two essential suprema of the same family agree `μ`-almost everywhere. -/
theorem IsEssSup.ae_eq [MeasurableSpace β] [PartialOrder β] {μ : Measure α}
    {X : ι → α → β} {M₁ M₂ : α → β} (h₁ : IsEssSup μ X M₁) (h₂ : IsEssSup μ X M₂) :
    M₁ =ᵐ[μ] M₂ := by
  sorry

/-- Two essential infima of the same family agree `μ`-almost everywhere. -/
theorem IsEssInf.ae_eq [MeasurableSpace β] [PartialOrder β] {μ : Measure α}
    {X : ι → α → β} {M₁ M₂ : α → β} (h₁ : IsEssInf μ X M₁) (h₂ : IsEssInf μ X M₂) :
    M₁ =ᵐ[μ] M₂ := by
  sorry

/-- `IsEssSup` is invariant under `μ`-almost-everywhere modification of the family and of the
candidate supremum. -/
theorem isEssSup_congr_ae [MeasurableSpace β] [Preorder β] {μ : Measure α}
    {X Y : ι → α → β} {M₁ M₂ : α → β} (hXY : ∀ i, X i =ᵐ[μ] Y i) (hM : M₁ =ᵐ[μ] M₂) :
    IsEssSup μ X M₁ ↔ IsEssSup μ Y M₂ := by
  sorry

/-- `IsEssInf` is invariant under `μ`-almost-everywhere modification of the family and of the
candidate infimum. -/
theorem isEssInf_congr_ae [MeasurableSpace β] [Preorder β] {μ : Measure α}
    {X Y : ι → α → β} {M₁ M₂ : α → β} (hXY : ∀ i, X i =ᵐ[μ] Y i) (hM : M₁ =ᵐ[μ] M₂) :
    IsEssInf μ X M₁ ↔ IsEssInf μ Y M₂ := by
  sorry

/-- Over an empty index type in a complete linear order, the constant `⊥` is an essential
supremum. -/
theorem isEssSup_empty [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [IsEmpty ι]
    (μ : Measure α) (X : ι → α → β) :
    IsEssSup μ X (fun _ ↦ ⊥) := by
  sorry

/-- Over an empty index type in a complete linear order, the constant `⊤` is an essential
infimum. -/
theorem isEssInf_empty [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [IsEmpty ι]
    (μ : Measure α) (X : ι → α → β) :
    IsEssInf μ X (fun _ ↦ ⊤) := by
  sorry

/-- Over a unique index, the single member is an essential supremum whenever it is `μ`-almost
everywhere measurable. -/
theorem isEssSup_unique [MeasurableSpace β] [Preorder β] [Unique ι] {μ : Measure α}
    {X : ι → α → β} (hX : AEMeasurable (X default) μ) :
    IsEssSup μ X (X default) := by
  sorry

/-- For a countable family in a second-countable complete linear order, the pointwise supremum is
an essential supremum without any `σ`-finiteness assumption on `μ`. -/
theorem isEssSup_iSup_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] {μ : Measure α} {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssSup μ X (fun ω ↦ ⨆ i, X i ω) := by
  sorry

/-- For a countable family in a second-countable complete linear order, the pointwise infimum is
an essential infimum without any `σ`-finiteness assumption on `μ`. -/
theorem isEssInf_iInf_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] {μ : Measure α} {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssInf μ X (fun ω ↦ ⨅ i, X i ω) := by
  sorry

/-- For a nonempty countable `μ`-a.e. bounded-above family in a second-countable conditionally
complete linear order, the pointwise supremum is an essential supremum without `σ`-finiteness. -/
theorem isEssSup_ciSup_of_countable [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] [Nonempty ι] {μ : Measure α} {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) :
    IsEssSup μ X (fun ω ↦ ⨆ i, X i ω) := by
  sorry

/-- **Countable superlevel cover on a `σ`-finite measure space.** For any family of measurable
functions into a second-countable linear order, a single countable subset `J` of indices (nonempty
when `ι` is nonempty) covers every strict superlevel set `{ω | u < f i ω}` up to a `μ`-null set. -/
theorem exists_countable_superlevel_cover (μ : Measure α) [SigmaFinite μ]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : ι → α → β) (hf : ∀ i, Measurable (f i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      ∀ (i : ι) (u : β), {ω | u < f i ω} ≤ᵐ[μ] ⋃ j ∈ J, {ω | u < f j ω} := by
  sorry

/-- **Countable sublevel cover on a `σ`-finite measure space.** Dual to
`exists_countable_superlevel_cover` for strict sublevel sets `{ω | f i ω < u}`. -/
theorem exists_countable_sublevel_cover (μ : Measure α) [SigmaFinite μ]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (f : ι → α → β) (hf : ∀ i, Measurable (f i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      ∀ (i : ι) (u : β), {ω | f i ω < u} ≤ᵐ[μ] ⋃ j ∈ J, {ω | f j ω < u} := by
  sorry

/-- **Existence and countable realizing subfamily in complete linear orders.** On a `σ`-finite
measure space, every family of `μ`-a.e. measurable functions valued in a second-countable complete
linear order admits a measurable essential supremum realized `μ`-almost everywhere by a countable
subfamily. -/
theorem exists_countable_isEssSup [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω := by
  sorry

/-- **Existence and countable realizing subfamily for essential infima in complete linear
orders.** -/
theorem exists_countable_isEssInf [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ Measurable M ∧ IsEssInf μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨅ j ∈ J, X j ω := by
  sorry

/-- Specialization of `exists_countable_isEssSup` to `ℝ≥0∞`-valued families. -/
theorem exists_countable_isEssSup_ennreal {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → ℝ≥0∞), J.Countable ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω :=
  exists_countable_isEssSup hX

/-- Specialization of `exists_countable_isEssSup` to `EReal`-valued families. -/
theorem exists_countable_isEssSup_ereal {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ (J : Set ι) (M : α → EReal), J.Countable ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω :=
  exists_countable_isEssSup hX

/-- **Existence and countable realizing subfamily for bounded-above families in conditionally
complete linear orders (including `ℝ`).** No measurability is assumed on the witnessing upper bound
`Y`. Uses `sSup ((X · ω) '' J)` rather than `⨆ j ∈ J, X j ω`, which in `ℝ` clamps negative values
at `sSup ∅ = 0` when `J ≠ Set.univ`. -/
theorem exists_countable_isEssSup_of_bddAbove [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ J.Nonempty ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ sSup ((fun j ↦ X j ω) '' J) := by
  sorry

/-- **Existence and countable realizing subfamily for bounded-below families in conditionally
complete linear orders (including `ℝ`).** -/
theorem exists_countable_isEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i) :
    ∃ (J : Set ι) (M : α → β), J.Countable ∧ J.Nonempty ∧ Measurable M ∧ IsEssInf μ X M ∧
      M =ᵐ[μ] fun ω ↦ sInf ((fun j ↦ X j ω) '' J) := by
  sorry

/-- Specialization of `exists_countable_isEssSup_of_bddAbove` to bounded-above real families. -/
theorem exists_countable_isEssSup_real [Nonempty ι] {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    ∃ (J : Set ι) (M : α → ℝ), J.Countable ∧ J.Nonempty ∧ Measurable M ∧ IsEssSup μ X M ∧
      M =ᵐ[μ] fun ω ↦ sSup ((fun j ↦ X j ω) '' J) :=
  exists_countable_isEssSup_of_bddAbove hX hbdd

/-- On a `σ`-finite measure space, an essential supremum in a complete linear order lies `μ`-almost
everywhere below every upper bound `Z : α → β`, even when `Z` is not measurable. -/
theorem IsEssSup.ae_le_of_forall_ae_le [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} {M : α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hM : IsEssSup μ X M)
    {Z : α → β} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    M ≤ᵐ[μ] Z := by
  sorry

/-- On a `σ`-finite measure space, an essential supremum of a nonempty bounded-above real family
lies `μ`-almost everywhere below every upper bound `Z : α → ℝ`, even when `Z` is not measurable. -/
theorem IsEssSup.ae_le_of_forall_ae_le_real [Nonempty ι] {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → ℝ} {M : α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hM : IsEssSup μ X M)
    {Z : α → ℝ} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    M ≤ᵐ[μ] Z := by
  sorry

end Layer1_1

/-! ### §1.2 Measurable representatives, sub-σ-algebra preservation, and scalar essSup comparison -/

section Layer1_2

variable {α β ι : Type*}

open scoped Classical in
/-- Measurable sanitization of `f` for supremum constructions: keeps `f` unchanged when `f` is
already measurable, chooses `h.mk f` when `f` is `μ`-almost everywhere measurable, and defaults to
the constant `sSup ∅` otherwise. -/
def measurableRepSup [MeasurableSpace α] [MeasurableSpace β] [SupSet β]
    (μ : Measure α) (f : α → β) : α → β :=
  if Measurable f then f
  else if h : AEMeasurable f μ then h.mk f
  else fun _ ↦ sSup ∅

open scoped Classical in
/-- Measurable sanitization of `f` for infimum constructions: keeps `f` unchanged when `f` is
already measurable, chooses `h.mk f` when `f` is `μ`-almost everywhere measurable, and defaults to
the constant `sInf ∅` otherwise. -/
def measurableRepInf [MeasurableSpace α] [MeasurableSpace β] [InfSet β]
    (μ : Measure α) (f : α → β) : α → β :=
  if Measurable f then f
  else if h : AEMeasurable f μ then h.mk f
  else fun _ ↦ sInf ∅

/-- `measurableRepSup μ f` is always measurable. -/
theorem measurable_measurableRepSup [MeasurableSpace α] [MeasurableSpace β] [SupSet β]
    (μ : Measure α) (f : α → β) : Measurable (measurableRepSup μ f) := by
  classical
  unfold measurableRepSup
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂.measurable_mk
  · exact measurable_const

/-- `measurableRepInf μ f` is always measurable. -/
theorem measurable_measurableRepInf [MeasurableSpace α] [MeasurableSpace β] [InfSet β]
    (μ : Measure α) (f : α → β) : Measurable (measurableRepInf μ f) := by
  classical
  unfold measurableRepInf
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂.measurable_mk
  · exact measurable_const

open scoped Classical in
/-- **Indexed essential supremum representative `iEssSup μ X : α → β`.** When `μ` is `σ`-finite, it
evaluates `sSup ((measurableRepSup μ (X j) ·) '' J)` over a countable superlevel-covering index set
`J`; otherwise it returns the constant `sSup ∅`. Because `measurableRepSup` leaves measurable
inputs untouched, `iEssSup μ X` is automatically `Measurable[m]` for every sub-`σ`-algebra `m` with
respect to which all `X i` are measurable. -/
def iEssSup [MeasurableSpace α] [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) : α → β :=
  if hμ : SigmaFinite μ then
    let f : ι → α → β := fun i ↦ measurableRepSup μ (X i)
    let hf : ∀ i, Measurable (f i) := fun i ↦ measurable_measurableRepSup μ (X i)
    let J : Set ι := (@exists_countable_superlevel_cover α β ι _ μ hμ _ _ _ _ _ _ f hf).choose
    fun ω ↦ sSup ((fun j ↦ f j ω) '' J)
  else fun _ ↦ sSup ∅

open scoped Classical in
/-- **Indexed essential infimum representative `iEssInf μ X : α → β`.** Dual to `iEssSup`. -/
def iEssInf [MeasurableSpace α] [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) : α → β :=
  if hμ : SigmaFinite μ then
    let f : ι → α → β := fun i ↦ measurableRepInf μ (X i)
    let hf : ∀ i, Measurable (f i) := fun i ↦ measurable_measurableRepInf μ (X i)
    let J : Set ι := (@exists_countable_sublevel_cover α β ι _ μ hμ _ _ _ _ _ _ f hf).choose
    fun ω ↦ sInf ((fun j ↦ f j ω) '' J)
  else fun _ ↦ sInf ∅

variable {m : MeasurableSpace α} [m0 : MeasurableSpace α]

/-- `iEssSup μ X` is unconditionally Borel measurable. -/
@[fun_prop]
theorem measurable_iEssSup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (X : ι → α → β) : Measurable (iEssSup μ X) := by
  sorry

/-- `iEssInf μ X` is unconditionally Borel measurable. -/
@[fun_prop]
theorem measurable_iEssInf [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (X : ι → α → β) : Measurable (iEssInf μ X) := by
  sorry

/-- `iEssSup μ X` is unconditionally strongly measurable when `β` is also pseudometrizable
(covering `ℝ`, `ℝ≥0`, `ℝ≥0∞`, and `EReal`). -/
@[fun_prop]
theorem stronglyMeasurable_iEssSup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) :
    StronglyMeasurable (iEssSup μ X) :=
  (measurable_iEssSup μ X).stronglyMeasurable

/-- `iEssInf μ X` is unconditionally strongly measurable when `β` is also pseudometrizable. -/
@[fun_prop]
theorem stronglyMeasurable_iEssInf [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (μ : Measure α) (X : ι → α → β) :
    StronglyMeasurable (iEssInf μ X) :=
  (measurable_iEssInf μ X).stronglyMeasurable

/-- **Sub-`σ`-algebra measurability preservation.** If `m ≤ m0` and every `X i` is `m`-measurable,
then `iEssSup μ X` is genuinely `m`-measurable (with no `σ`-finiteness assumption on `μ.trim hm`). -/
theorem measurable_iEssSup_of_le [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) (μ : Measure α) {X : ι → α → β}
    (hX : ∀ i, Measurable[m] (X i)) :
    Measurable[m] (iEssSup μ X) := by
  sorry

/-- **Sub-`σ`-algebra strong measurability preservation.** If `m ≤ m0` and every `X i` is
`m`-strongly measurable, then `iEssSup μ X` is `m`-strongly measurable. -/
theorem stronglyMeasurable_iEssSup_of_le [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] (hm : m ≤ m0) (μ : Measure α)
    {X : ι → α → β} (hX : ∀ i, StronglyMeasurable[m] (X i)) :
    StronglyMeasurable[m] (iEssSup μ X) := by
  have h : Measurable[m] (iEssSup μ X) :=
    measurable_iEssSup_of_le hm μ fun i ↦ (hX i).measurable
  let _ := m
  exact h.stronglyMeasurable

/-- **Sub-`σ`-algebra measurability preservation for `iEssInf`.** -/
theorem measurable_iEssInf_of_le [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) (μ : Measure α) {X : ι → α → β}
    (hX : ∀ i, Measurable[m] (X i)) :
    Measurable[m] (iEssInf μ X) := by
  sorry

/-- On `[SigmaFinite μ]`, `iEssSup μ X` satisfies `IsEssSup μ X` for any `μ`-a.e. measurable
family valued in a second-countable complete linear order. -/
theorem isEssSup_iEssSup [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssSup μ X (iEssSup μ X) := by
  sorry

/-- On `[SigmaFinite μ]`, `iEssInf μ X` satisfies `IsEssInf μ X` for any `μ`-a.e. measurable
family valued in a second-countable complete linear order. -/
theorem isEssInf_iEssInf [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsEssInf μ X (iEssInf μ X) := by
  sorry

/-- Every member `X i` is `μ`-almost everywhere bounded above by `iEssSup μ X` (complete order). -/
theorem le_iEssSup_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) (i : ι) :
    X i ≤ᵐ[μ] iEssSup μ X :=
  (isEssSup_iEssSup hX).2.1 i

/-- `iEssSup μ X` is `μ`-almost everywhere at most any upper bound `Z` (measurable or not). -/
theorem iEssSup_ae_le [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    {Z : α → β} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    iEssSup μ X ≤ᵐ[μ] Z :=
  (isEssSup_iEssSup hX).ae_le_of_forall_ae_le hX hZ

/-- `iEssInf μ X` is `μ`-almost everywhere at most every member `X i` (complete order). -/
theorem iEssInf_le_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) (i : ι) :
    iEssInf μ X ≤ᵐ[μ] X i :=
  (isEssInf_iEssInf hX).2.1 i

/-- Any lower bound `Z` (measurable or not) is `μ`-almost everywhere at most `iEssInf μ X`. -/
theorem ae_le_iEssInf [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    {Z : α → β} (hZ : ∀ i, Z ≤ᵐ[μ] X i) :
    Z ≤ᵐ[μ] iEssInf μ X := by
  sorry

/-- On `[SigmaFinite μ]`, `iEssSup μ X` satisfies `IsEssSup μ X` for any nonempty `μ`-a.e.
measurable bounded-above family in a conditionally complete linear order (such as `ℝ`). -/
theorem isEssSup_iEssSup_of_bddAbove [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) :
    IsEssSup μ X (iEssSup μ X) := by
  sorry

/-- On `[SigmaFinite μ]`, `iEssInf μ X` satisfies `IsEssInf μ X` for any nonempty `μ`-a.e.
measurable bounded-below family in a conditionally complete linear order (such as `ℝ`). -/
theorem isEssInf_iEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i) :
    IsEssInf μ X (iEssInf μ X) := by
  sorry

/-- Every member `X i` is `μ`-almost everywhere at most `iEssSup μ X` for bounded-above families. -/
theorem le_iEssSup_ae_of_bddAbove [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y) (i : ι) :
    X i ≤ᵐ[μ] iEssSup μ X :=
  (isEssSup_iEssSup_of_bddAbove hX hbdd).2.1 i

/-- `iEssSup μ X` is `μ`-almost everywhere at most any upper bound `Z` (measurable or not) for a
nonempty `μ`-a.e. measurable family. -/
theorem iEssSup_ae_le_of_bddAbove [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) {Z : α → β} (hZ : ∀ i, X i ≤ᵐ[μ] Z) :
    iEssSup μ X ≤ᵐ[μ] Z := by
  sorry

/-- `iEssInf μ X` is `μ`-almost everywhere at most `X i` for bounded-below families. -/
theorem iEssInf_le_ae_of_bddBelow [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i) (i : ι) :
    iEssInf μ X ≤ᵐ[μ] X i :=
  (isEssInf_iEssInf_of_bddBelow hX hbdd).2.1 i

/-- Any lower bound `Z` (measurable or not) is `μ`-almost everywhere at most `iEssInf μ X` for a
nonempty `μ`-a.e. measurable family. -/
theorem ae_le_iEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) {Z : α → β} (hZ : ∀ i, Z ≤ᵐ[μ] X i) :
    Z ≤ᵐ[μ] iEssInf μ X := by
  sorry

/-- Congruence of `iEssSup` under `μ`-almost-everywhere equality of members (complete order). -/
theorem iEssSup_congr_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X Y : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    iEssSup μ X =ᵐ[μ] iEssSup μ Y := by
  sorry

/-- Monotonicity of `iEssSup` under `μ`-almost-everywhere pointwise domination (complete order). -/
theorem iEssSup_mono_ae [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X Y : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    iEssSup μ X ≤ᵐ[μ] iEssSup μ Y := by
  sorry

/-- Reindexing `iEssSup` along an equivalence leaves it unchanged `μ`-almost everywhere. -/
theorem Equiv.iEssSup_comp {κ : Type*} [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] (e : κ ≃ ι) {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun k ↦ X (e k)) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- Restricting the measure to a set `s` commutes `μ.restrict s`-almost everywhere with `iEssSup`. -/
theorem iEssSup_restrict_ae_eq [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] (s : Set α) {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup (μ.restrict s) X =ᵐ[μ.restrict s] iEssSup μ X := by
  sorry

/-- Replacing `μ` by an absolutely continuous `σ`-finite measure `ν ≪ μ` preserves `iEssSup`
`ν`-almost everywhere (in sharp contrast to scalar `MeasureTheory.essSup`, which only satisfies
`essSup f ν ≤ essSup f μ`). -/
theorem iEssSup_ae_eq_of_absolutelyContinuous [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (hνμ : ν ≪ μ)
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup ν X =ᵐ[ν] iEssSup μ X := by
  sorry

/-- On a countable index type, `iEssSup μ X` agrees `μ`-almost everywhere with the pointwise
supremum `⨆ i, X i`. -/
theorem iEssSup_ae_eq_iSup [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] [Countable ι]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ X =ᵐ[μ] fun ω ↦ ⨆ i, X i ω := by
  sorry

/-- Over a nonempty finite index set `s : Finset ι`, `iEssSup` over the subtype `s` agrees
`μ`-almost everywhere with the finite pointwise supremum `s.sup' hs X`. -/
theorem iEssSup_finset_ae_eq_sup' [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {s : Finset ι} (hs : s.Nonempty) {X : ι → α → β}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    haveI : Nonempty s := hs.to_subtype
    iEssSup μ (fun i : s ↦ X i.1) =ᵐ[μ] fun ω ↦ s.sup' hs (fun i ↦ X i ω) := by
  sorry

/-- Over `Bool`, `iEssSup` agrees `μ`-almost everywhere with the binary lattice join `f ⊔ g`. -/
theorem iEssSup_bool_ae_eq_sup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {f g : α → β}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    iEssSup μ (fun b : Bool ↦ cond b f g) =ᵐ[μ] f ⊔ g := by
  sorry

/-- **Interchange of family `iEssSup` and Mathlib's single-function scalar `MeasureTheory.essSup`.**
On a `σ`-finite measure space, the scalar essential supremum of `iEssSup μ X` equals the supremum
of the scalar essential suprema `essSup (X i) μ`. -/
theorem essSup_iEssSup_eq_iSup_essSup [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    essSup (iEssSup μ X) μ = ⨆ i, essSup (X i) μ := by
  sorry

/-- **Interchange of family `iEssInf` and Mathlib's single-function scalar `MeasureTheory.essInf`.** -/
theorem essInf_iEssInf_eq_iInf_essInf [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    essInf (iEssInf μ X) μ = ⨅ i, essInf (X i) μ := by
  sorry

end Layer1_2

/-! ### §1.3 Algebraic, order-isomorphism, and casting laws -/

section Layer1_3

variable {α β γ ι : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- Order isomorphisms commute `μ`-almost everywhere with `iEssSup`. -/
theorem OrderIso.comp_iEssSup_ae_eq [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [CompleteLinearOrder γ] [TopologicalSpace γ] [OrderTopology γ] [SecondCountableTopology γ]
    [MeasurableSpace γ] [BorelSpace γ] (φ : β ≃o γ) {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    (fun ω ↦ φ (iEssSup μ X ω)) =ᵐ[μ] iEssSup μ (fun i ω ↦ φ (X i ω)) := by
  sorry

/-- Negation on `EReal` exchanges `iEssSup` and `iEssInf`. -/
theorem iEssSup_neg_ereal {X : ι → α → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun i ω ↦ -X i ω) =ᵐ[μ] fun ω ↦ -iEssInf μ X ω := by
  sorry

/-- Negation on `ℝ` exchanges `iEssSup` of a bounded-above `-X` (i.e. bounded-below `X`) with
`-iEssInf`. -/
theorem iEssSup_neg_real [Nonempty ι] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) :
    iEssSup μ (fun i ω ↦ -X i ω) =ᵐ[μ] fun ω ↦ -iEssInf μ X ω := by
  sorry

/-- Translation law for `iEssSup` of real families. -/
theorem iEssSup_add_const_real [Nonempty ι] {X : ι → α → ℝ} {Z : α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (fun i ↦ X i + Z) =ᵐ[μ] iEssSup μ X + Z := by
  sorry

/-- Subadditivity of `iEssSup` for two bounded-above real families. -/
theorem iEssSup_add_le_real [Nonempty ι] {X Y : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hbddX : ∃ U : α → ℝ, ∀ i, X i ≤ᵐ[μ] U) (hbddY : ∃ V : α → ℝ, ∀ i, Y i ≤ᵐ[μ] V) :
    iEssSup μ (fun i ↦ X i + Y i) ≤ᵐ[μ] iEssSup μ X + iEssSup μ Y := by
  sorry

/-- Nonnegative scalar multiplication commutes with `iEssSup` of real families. -/
theorem iEssSup_const_smul_of_nonneg [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (fun i ↦ c • X i) =ᵐ[μ] c • iEssSup μ X := by
  sorry

/-- Nonpositive scalar multiplication turns `iEssSup` into `iEssInf` on real families. -/
theorem iEssSup_const_smul_of_nonpos [Nonempty ι] {c : ℝ} (hc : c ≤ 0) {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) :
    iEssSup μ (fun i ↦ c • X i) =ᵐ[μ] c • iEssInf μ X := by
  sorry

/-- Translation law for `iEssSup` of `ℝ≥0∞` families (`[Nonempty ι]` is essential). -/
theorem iEssSup_add_const_ennreal [Nonempty ι] {X : ι → α → ℝ≥0∞} {Z : α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ) :
    iEssSup μ (fun i ↦ X i + Z) =ᵐ[μ] iEssSup μ X + Z := by
  sorry

/-- Multiplication by any constant `c : ℝ≥0∞` (`0` and `∞` included) commutes with `iEssSup`. -/
theorem iEssSup_const_mul_ennreal (c : ℝ≥0∞) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun i ω ↦ c * X i ω) =ᵐ[μ] fun ω ↦ c * iEssSup μ X ω := by
  sorry

/-- Multiplication by a finite constant `c ≠ ∞` commutes with `iEssInf` on nonempty `ℝ≥0∞`
families (`c ≠ ∞` and `[Nonempty ι]` are both essential). -/
theorem iEssInf_const_mul_ennreal [Nonempty ι] {c : ℝ≥0∞} (hc : c ≠ ∞) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssInf μ (fun i ω ↦ c * X i ω) =ᵐ[μ] fun ω ↦ c * iEssInf μ X ω := by
  sorry

/-- `ENNReal.ofReal` commutes `μ`-almost everywhere with `iEssSup` of bounded-above real
families. -/
theorem ofReal_iEssSup_ae_eq [Nonempty ι] {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    (fun ω ↦ ENNReal.ofReal (iEssSup μ X ω)) =ᵐ[μ]
      iEssSup μ (fun i ω ↦ ENNReal.ofReal (X i ω)) := by
  sorry

/-- Coercion `(↑) : ℝ → EReal` commutes `μ`-almost everywhere with `iEssSup` of bounded-above real
families. -/
theorem coe_ereal_iEssSup_ae_eq [Nonempty ι] {X : ι → α → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    (fun ω ↦ ((iEssSup μ X ω : ℝ) : EReal)) =ᵐ[μ] iEssSup μ (fun i ω ↦ (X i ω : EReal)) := by
  sorry

/-- `ENNReal.toReal` commutes `μ`-almost everywhere with `iEssSup` of `ℝ≥0∞` families bounded above
by a `μ`-a.e. finite function. -/
theorem toReal_iEssSup_ennreal_ae_eq [Nonempty ι] {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ≥0∞, (∀ᵐ ω ∂μ, Y ω ≠ ∞) ∧ ∀ i, X i ≤ᵐ[μ] Y) :
    (fun ω ↦ (iEssSup μ X ω).toReal) =ᵐ[μ] iEssSup μ (fun i ω ↦ (X i ω).toReal) := by
  sorry

end Layer1_3

/-! ## Layer 2: Complete and conditionally complete lattice structures on `L⁰` and `Lᵖ` -/

/-! ### §2.1 Complete lattices on `ℝ≥0∞`- and `EReal`-valued `AEEqFun` and `TauCeti.L0` -/

section Layer2_1

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Scoped complete lattice structure on `α →ₘ[μ] ℝ≥0∞` over a `σ`-finite measure space, extending
`AEEqFun.instLattice` definitionally so binary `⊔` and `⊓` have no instance diamonds. -/
scoped instance instCompleteLatticeAEEqFunENNReal [SigmaFinite μ] :
    CompleteLattice (α →ₘ[μ] ℝ≥0∞) :=
  { AEEqFun.instLattice with
    sSup s := AEEqFun.mk (iEssSup μ (fun f : s ↦ (f.1 : α → ℝ≥0∞)))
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
    sInf s := AEEqFun.mk (iEssInf μ (fun f : s ↦ (f.1 : α → ℝ≥0∞)))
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
      filter_upwards [AEEqFun.coeFn_const α (⊤ : ℝ≥0∞) (μ := μ)] with ω hω
      rw [hω]
      exact le_top
    bot := AEEqFun.const α ⊥
    bot_le f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_const α (⊥ : ℝ≥0∞) (μ := μ)] with ω hω
      rw [hω]
      exact bot_le }

/-- Scoped complete lattice structure on `α →ₘ[μ] EReal` over a `σ`-finite measure space, extending
`AEEqFun.instLattice` definitionally. -/
scoped instance instCompleteLatticeAEEqFunEReal [SigmaFinite μ] :
    CompleteLattice (α →ₘ[μ] EReal) :=
  { AEEqFun.instLattice with
    sSup s := AEEqFun.mk (iEssSup μ (fun f : s ↦ (f.1 : α → EReal)))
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
    sInf s := AEEqFun.mk (iEssInf μ (fun f : s ↦ (f.1 : α → EReal)))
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
      filter_upwards [AEEqFun.coeFn_const α (⊤ : EReal) (μ := μ)] with ω hω
      rw [hω]
      exact le_top
    bot := AEEqFun.const α ⊥
    bot_le f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_const α (⊥ : EReal) (μ := μ)] with ω hω
      rw [hω]
      exact bot_le }

/-- Diamond-free transfer of a `CompleteLattice` structure across an order isomorphism `e : L ≃o M`
whose source `L` already carries a `Lattice` instance, keeping `⊔` and `⊓` definitionally equal to
`[Lattice L]`. -/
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

/-- Order isomorphism between `TauCeti.L0 E μ` and `α →ₘ[μ] E`, upgrading
`TauCeti.L0.equivAEEqFun` via `TauCeti.L0.le_def`. -/
def orderIsoL0AEEqFun {E : Type*} [TopologicalSpace E] [Preorder E] :
    TauCeti.L0 E μ ≃o (α →ₘ[μ] E) where
  toEquiv := TauCeti.L0.equivAEEqFun
  map_rel_iff' := by
    intro f g
    simp only [TauCeti.L0.equivAEEqFun_apply, ← TauCeti.L0.le_def]

/-- Scoped complete lattice structure on `TauCeti.L0 ℝ≥0∞ μ`, extending `TauCeti.L0.instLattice`
definitionally. -/
scoped instance instCompleteLatticeL0ENNReal [SigmaFinite μ] :
    CompleteLattice (TauCeti.L0 ℝ≥0∞ μ) :=
  completeLatticeOfOrderIso (orderIsoL0AEEqFun (E := ℝ≥0∞) (μ := μ))

/-- Scoped complete lattice structure on `TauCeti.L0 EReal μ`, extending `TauCeti.L0.instLattice`
definitionally. -/
scoped instance instCompleteLatticeL0EReal [SigmaFinite μ] :
    CompleteLattice (TauCeti.L0 EReal μ) :=
  completeLatticeOfOrderIso (orderIsoL0AEEqFun (E := EReal) (μ := μ))

/-- Representative of `⨆ i, f i` in `α →ₘ[μ] ℝ≥0∞` agrees `μ`-almost everywhere with `iEssSup`. -/
theorem coeFn_iSup_aeEqFun_ennreal [SigmaFinite μ] (f : ι → α →ₘ[μ] ℝ≥0∞) :
    ⇑(⨆ i, f i) =ᵐ[μ] iEssSup μ (fun i ↦ (f i : α → ℝ≥0∞)) := by
  sorry

/-- Representative of `⨆ i, f i` in `α →ₘ[μ] EReal` agrees `μ`-almost everywhere with `iEssSup`. -/
theorem coeFn_iSup_aeEqFun_ereal [SigmaFinite μ] (f : ι → α →ₘ[μ] EReal) :
    ⇑(⨆ i, f i) =ᵐ[μ] iEssSup μ (fun i ↦ (f i : α → EReal)) := by
  sorry

/-- Every subset `s` of `α →ₘ[μ] ℝ≥0∞` admits a countable subset `t ⊆ s` with `sSup s = ⨆ f ∈ t, f`. -/
theorem exists_countable_sSup_eq_biSup_ennreal [SigmaFinite μ] (s : Set (α →ₘ[μ] ℝ≥0∞)) :
    ∃ t ⊆ s, t.Countable ∧ sSup s = ⨆ f ∈ t, f := by
  sorry

/-- Every subset `s` of `α →ₘ[μ] EReal` admits a countable subset `t ⊆ s` with `sSup s = ⨆ f ∈ t, f`. -/
theorem exists_countable_sSup_eq_biSup_ereal [SigmaFinite μ] (s : Set (α →ₘ[μ] EReal)) :
    ∃ t ⊆ s, t.Countable ∧ sSup s = ⨆ f ∈ t, f := by
  sorry

/-- Frame and coframe distributivity on `α →ₘ[μ] ℝ≥0∞`: binary meets distribute over arbitrary
suprema and binary joins distribute over arbitrary infima (even though `α →ₘ[μ] ℝ≥0∞` is not
completely distributive on atomless spaces). -/
theorem inf_sSup_and_sup_sInf_aeEqFun_ennreal [SigmaFinite μ] (f : α →ₘ[μ] ℝ≥0∞)
    (s : Set (α →ₘ[μ] ℝ≥0∞)) :
    f ⊓ sSup s = ⨆ g ∈ s, f ⊓ g ∧ f ⊔ sInf s = ⨅ g ∈ s, f ⊔ g := by
  sorry

/-- `TauCeti.L0.toAEEqFun` commutes with arbitrary `iSup` on `TauCeti.L0 ℝ≥0∞ μ`. -/
theorem toAEEqFun_iSup_l0_ennreal [SigmaFinite μ] (f : ι → TauCeti.L0 ℝ≥0∞ μ) :
    (⨆ i, f i).toAEEqFun = ⨆ i, (f i).toAEEqFun := by
  sorry

/-- The supremum in `α →ₘ[μ] ℝ≥0∞` of unit indicators of null-measurable sets `(A i)` has
representative `iEssSup μ (fun i ↦ (A i).indicator 1)` (the measure-algebra supremum). -/
theorem coeFn_iSup_indicator_one [SigmaFinite μ] {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) μ) :
    ⇑(⨆ i, AEEqFun.mk ((A i).indicator (1 : α → ℝ≥0∞))
        (aestronglyMeasurable_const.indicator₀ (hA i))) =ᵐ[μ]
      iEssSup μ (fun i ↦ (A i).indicator (1 : α → ℝ≥0∞)) := by
  sorry

end Layer2_1

/-! ### §2.2 Conditionally complete lattice on real `AEEqFun` and `TauCeti.L0`, and metric convergence -/

section Layer2_2

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

open scoped Classical in
/-- Scoped Dedekind-complete (`ConditionallyCompleteLattice`) structure on `α →ₘ[μ] ℝ` over a
`σ`-finite measure space, extending `AEEqFun.instLattice` definitionally and assigning `0` to empty
or unbounded subsets (matching `Real`'s convention). -/
scoped instance instConditionallyCompleteLatticeAEEqFunReal [SigmaFinite μ] :
    ConditionallyCompleteLattice (α →ₘ[μ] ℝ) :=
  { AEEqFun.instLattice with
    sSup s :=
      if s.Nonempty ∧ BddAbove s then
        AEEqFun.mk (iEssSup μ (fun f : s ↦ (f.1 : α → ℝ)))
          (stronglyMeasurable_iEssSup μ _).aestronglyMeasurable
      else 0
    sInf s :=
      if s.Nonempty ∧ BddBelow s then
        AEEqFun.mk (iEssInf μ (fun f : s ↦ (f.1 : α → ℝ)))
          (stronglyMeasurable_iEssInf μ _).aestronglyMeasurable
      else 0
    isLUB_csSup s hne hbdd := by
      have hcond : s.Nonempty ∧ BddAbove s := ⟨hne, hbdd⟩
      have : Nonempty s := hne.to_subtype
      obtain ⟨g, hg⟩ := hbdd
      have hbdd' : ∃ Y : α → ℝ, ∀ f : s, (f.1 : α → ℝ) ≤ᵐ[μ] Y :=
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
      have hbdd' : ∃ Y : α → ℝ, ∀ f : s, Y ≤ᵐ[μ] (f.1 : α → ℝ) :=
        ⟨g, fun f ↦ (AEEqFun.coeFn_le).mpr (hg f.2)⟩
      refine ⟨fun f hf ↦ ?_, fun l hl ↦ ?_⟩
      · rw [ite_eq_left hcond, ← AEEqFun.coeFn_le]
        exact (AEEqFun.coeFn_mk _ _).trans_le
          (iEssInf_le_ae_of_bddBelow (fun k : s ↦ k.1.aemeasurable) hbdd' ⟨f, hf⟩)
      · rw [ite_eq_left hcond, ← AEEqFun.coeFn_le]
        exact (ae_le_iEssInf_of_bddBelow (fun k : s ↦ k.1.aemeasurable)
          fun k ↦ (AEEqFun.coeFn_le).mpr (hl k.2)).trans_eq (AEEqFun.coeFn_mk _ _).symm }

/-- Diamond-free transfer of a `ConditionallyCompleteLattice` structure across an order isomorphism
`e : L ≃o M` whose source `L` already carries a `Lattice` instance, keeping `⊔` and `⊓`
definitionally equal to `[Lattice L]`. -/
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

/-- Scoped Dedekind-complete (`ConditionallyCompleteLattice`) structure on `TauCeti.L0 ℝ μ`,
extending `TauCeti.L0.instLattice` definitionally and assigning `0` to empty or unbounded subsets. -/
scoped instance instConditionallyCompleteLatticeL0Real [SigmaFinite μ] :
    ConditionallyCompleteLattice (TauCeti.L0 ℝ μ) :=
  conditionallyCompleteLatticeOfOrderIso (orderIsoL0AEEqFun (E := ℝ) (μ := μ))

/-- A subset `s` of `α →ₘ[μ] ℝ` is bounded above in the `μ`-a.e. order if and only if its
representatives admit a common `μ`-almost-everywhere real upper bound. -/
theorem bddAbove_aeEqFun_real_iff [SigmaFinite μ] {s : Set (α →ₘ[μ] ℝ)} :
    BddAbove s ↔ ∃ Y : α → ℝ, ∀ f ∈ s, (f : α → ℝ) ≤ᵐ[μ] Y := by
  sorry

/-- Representative of `sSup s` for a nonempty bounded-above subset `s` of `α →ₘ[μ] ℝ`. -/
theorem coeFn_sSup_aeEqFun_real [SigmaFinite μ] {s : Set (α →ₘ[μ] ℝ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ⇑(sSup s) =ᵐ[μ] iEssSup μ (fun f : s ↦ (f.1 : α → ℝ)) := by
  sorry

/-- `sSup ∅ = 0` in `α →ₘ[μ] ℝ`, matching `Real`'s conditionally complete lattice convention. -/
@[simp]
theorem csSup_empty_aeEqFun_real [SigmaFinite μ] : sSup (∅ : Set (α →ₘ[μ] ℝ)) = 0 := by
  sorry

/-- `sSup s = 0` for an unbounded-above subset `s` of `α →ₘ[μ] ℝ`. -/
theorem csSup_of_not_bddAbove_aeEqFun_real [SigmaFinite μ] {s : Set (α →ₘ[μ] ℝ)}
    (h : ¬BddAbove s) : sSup s = 0 := by
  sorry

/-- Every nonempty bounded-above subset of `α →ₘ[μ] ℝ` admits a countable nonempty subset with the
same supremum. -/
theorem exists_countable_sSup_eq_aeEqFun_real [SigmaFinite μ] {s : Set (α →ₘ[μ] ℝ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ t ⊆ s, t.Countable ∧ t.Nonempty ∧ sSup s = sSup t := by
  sorry

/-- `TauCeti.L0.toAEEqFun` commutes with `sSup` on nonempty bounded-above subsets of
`TauCeti.L0 ℝ μ`. -/
theorem toAEEqFun_sSup_l0_real [SigmaFinite μ] {s : Set (TauCeti.L0 ℝ μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    (sSup s).toAEEqFun = sSup (TauCeti.L0.toAEEqFun '' s) := by
  sorry

/-- Order-metric compatibility on a finite measure space: every monotone bounded-above sequence in
`TauCeti.L0 ℝ μ` converges in `TauCeti.L0`'s bounded-integral metric (convergence in measure) to
its lattice supremum `⨆ n, f n`. -/
theorem tendsto_l0_iSup_of_monotone [IsFiniteMeasure μ] {f : ℕ → TauCeti.L0 ℝ μ}
    (hmono : Monotone f) (hbdd : BddAbove (Set.range f)) :
    Tendsto f atTop (𝓝 (⨆ n, f n)) := by
  sorry

end Layer2_2

/-! ### §2.3 Order-completeness (Dedekind completeness) of `Lp ℝ p μ` and `Lp ℝ ∞ μ` -/

section Layer2_3

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

open scoped Classical in
/-- Scoped Dedekind-complete (`ConditionallyCompleteLattice`) structure on `Lp ℝ p μ` (for all
`p : ℝ≥0∞`, including **`Lp ℝ ∞ μ`** at `p = ∞`) over a `σ`-finite measure space, extending
`Lp.instLattice` definitionally and assigning `0` to empty or unbounded subsets. Any nonempty
subset bounded above in `Lp ℝ p μ` is sandwiched between a member `f₀ ∈ Lp ℝ p μ` and an upper
bound `g ∈ Lp ℝ p μ`, so its `L⁰`-supremum satisfies `‖M x‖ ≤ ‖f₀ x‖ + ‖g x‖` `μ`-a.e. and belongs
to `Lp ℝ p μ`. -/
scoped instance instConditionallyCompleteLatticeLpReal [SigmaFinite μ] {p : ℝ≥0∞} :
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

/-- Coercion `Lp ℝ p μ → (α →ₘ[μ] ℝ)` preserves `sSup` of nonempty bounded-above sets: `Lp ℝ p μ`
is an order-closed (Dedekind-complete) sublattice of `α →ₘ[μ] ℝ` for all `p : ℝ≥0∞`. -/
theorem coe_sSup_Lp_eq_sSup_image [SigmaFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ((sSup s : Lp ℝ p μ) : α →ₘ[μ] ℝ) = sSup (Subtype.val '' s) := by
  sorry

/-- Coercion `Lp ℝ p μ → (α →ₘ[μ] ℝ)` preserves `sInf` of nonempty bounded-below sets. -/
theorem coe_sInf_Lp_eq_sInf_image [SigmaFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddBelow s) :
    ((sInf s : Lp ℝ p μ) : α →ₘ[μ] ℝ) = sInf (Subtype.val '' s) := by
  sorry

/-- Representative of `sSup s` in `Lp ℝ p μ` (including `p = ∞`) agrees `μ`-almost everywhere with
`iEssSup`. -/
theorem coeFn_sSup_Lp [SigmaFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ⇑(sSup s) =ᵐ[μ] iEssSup μ (fun f : s ↦ (f.1 : α → ℝ)) := by
  sorry

/-- Super Dedekind completeness (countable sup property) of `Lp ℝ p μ` for all `p : ℝ≥0∞`. -/
theorem exists_countable_sSup_Lp [SigmaFinite μ] {p : ℝ≥0∞} {s : Set (Lp ℝ p μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ t ⊆ s, t.Countable ∧ t.Nonempty ∧ sSup s = sSup t := by
  sorry

/-- A subset of `Lp ℝ ∞ μ` is order-bounded above if and only if it is uniformly `μ`-almost
everywhere bounded above by a real constant. -/
theorem bddAbove_Lp_top_iff [SigmaFinite μ] {s : Set (Lp ℝ ∞ μ)} :
    BddAbove s ↔ ∃ C : ℝ, ∀ f ∈ s, (f : α → ℝ) ≤ᵐ[μ] fun _ ↦ C := by
  sorry

/-- For a nonempty order-bounded set of nonnegative elements in `Lp ℝ ∞ μ`, the `L^∞` norm of
`sSup s` equals the supremum of the `L^∞` norms of its elements (`L^∞` is an `M`-space). -/
theorem norm_sSup_Lp_top_of_nonneg [SigmaFinite μ] {s : Set (Lp ℝ ∞ μ)}
    (hne : s.Nonempty) (hbdd : BddAbove s) (hnn : ∀ f ∈ s, 0 ≤ f) :
    ‖sSup s‖ = ⨆ f : s, ‖f.1‖ := by
  sorry

end Layer2_3

/-! ## Layer 3: Directed families, measurable pasting, and limit theorems -/

/-! ### §3.1 Monotone realizing sequences for directed families -/

section Layer3_1

variable {α β ι : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **Monotone realizing sequence for upward-directed families (complete order).** If `X` is
upward-directed in the `μ`-a.e. order `≤ᵐ[μ]`, there exists an index sequence `u : ℕ → ι` along
which `X (u n)` is `μ`-almost everywhere nondecreasing and converges `μ`-almost everywhere to
`iEssSup μ X`. -/
theorem exists_seq_monotone_ae_tendsto_iEssSup [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∃ u : ℕ → ι, (∀ n, X (u n) ≤ᵐ[μ] X (u (n + 1))) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssSup μ X ω)) := by
  sorry

/-- **Antitone realizing sequence for downward-directed families (complete order).** -/
theorem exists_seq_antitone_ae_tendsto_iEssInf [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X) :
    ∃ u : ℕ → ι, (∀ n, X (u (n + 1)) ≤ᵐ[μ] X (u n)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssInf μ X ω)) := by
  sorry

/-- **Monotone realizing sequence for bounded-above upward-directed families in conditionally
complete linear orders (including `ℝ`).** -/
theorem exists_seq_monotone_ae_tendsto_iEssSup_of_bddAbove [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, X i ≤ᵐ[μ] Y)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∃ u : ℕ → ι, (∀ n, X (u n) ≤ᵐ[μ] X (u (n + 1))) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssSup μ X ω)) := by
  sorry

/-- **Antitone realizing sequence for bounded-below downward-directed families in conditionally
complete linear orders (including `ℝ`).** -/
theorem exists_seq_antitone_ae_tendsto_iEssInf_of_bddBelow [ConditionallyCompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [Nonempty ι] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (hbdd : ∃ Y : α → β, ∀ i, Y ≤ᵐ[μ] X i)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X) :
    ∃ u : ℕ → ι, (∀ n, X (u (n + 1)) ≤ᵐ[μ] X (u n)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (iEssInf μ X ω)) := by
  sorry

/-- On a finite measure space, a bounded-above upward-directed family of real random variables
admits an index sequence `u : ℕ → ι` such that `X (u n)` is `μ`-almost everywhere nondecreasing and
converges in measure (`MeasureTheory.TendstoInMeasure`) to `iEssSup μ X`. -/
theorem exists_seq_monotone_tendstoInMeasure_iEssSup {μ : Measure α} [IsFiniteMeasure μ]
    [Nonempty ι] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∃ u : ℕ → ι, (∀ n, X (u n) ≤ᵐ[μ] X (u (n + 1))) ∧
      TendstoInMeasure μ (fun n ↦ X (u n)) atTop (iEssSup μ X) := by
  sorry

/-- On a finite measure space, a nonempty bounded-above upward-directed subset `s` of
`TauCeti.L0 ℝ μ` admits a monotone sequence in `s` converging to `sSup s` in the `L⁰` metric. -/
theorem exists_seq_monotone_tendsto_l0_sSup {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set (TauCeti.L0 ℝ μ)} (hne : s.Nonempty) (hbdd : BddAbove s)
    (hdir : DirectedOn (· ≤ ·) s) :
    ∃ f : ℕ → TauCeti.L0 ℝ μ, (∀ n, f n ∈ s) ∧ Monotone f ∧ Tendsto f atTop (𝓝 (sSup s)) := by
  sorry

end Layer3_1

/-! ### §3.2 `m`-measurable pasting (`IsPasteClosedAE`), pasting hull (`PasteTree`), and finite suprema -/

section Layer3_2

variable {α β ι : Type*}

open scoped Classical in
/-- A family `X : ι → α → β` is **closed under `m`-measurable pasting** modulo `μ`-null sets when,
for every pair of indices `i, j` and every `m`-measurable set `A`, some member `X k` agrees
`μ`-almost everywhere with `A.piecewise (X i) (X j)` (requiring no additive structure on `β`). -/
def IsPasteClosedAE (m : MeasurableSpace α) {_m0 : MeasurableSpace α} (μ : Measure α)
    (X : ι → α → β) : Prop :=
  ∀ (i j : ι) ⦃A : Set α⦄, MeasurableSet[m] A →
    ∃ k : ι, X k =ᵐ[μ] A.piecewise (X i) (X j)

/-- Formal binary decision trees of `m`-measurable sets with leaves in `ι`, indexing the closure of
an arbitrary family `X : ι → α → β` under finite `m`-measurable pasting. -/
inductive PasteTree {α : Type*} (m : MeasurableSpace α) (ι : Type*)
  | leaf (i : ι) : PasteTree m ι
  | node {A : Set α} (hA : MeasurableSet[m] A) (t₁ t₂ : PasteTree m ι) : PasteTree m ι

instance instNonemptyPasteTree {m : MeasurableSpace α} [Nonempty ι] : Nonempty (PasteTree m ι) :=
  ⟨.leaf (Classical.arbitrary ι)⟩

open scoped Classical in
/-- Evaluation of a `PasteTree m ι` on a family `X : ι → α → β` via iterated `m`-measurable
piecewise pasting `A.piecewise (t₁.eval X) (t₂.eval X)`. -/
def PasteTree.eval {m : MeasurableSpace α} (X : ι → α → β) : PasteTree m ι → α → β
  | .leaf i => X i
  | .node (A := A) _ t₁ t₂ => A.piecewise (t₁.eval X) (t₂.eval X)

/-- Finite-supremum closure of a family `X : ι → α → β` indexed by nonempty finite subsets. -/
def finsetSupClosure [SemilatticeSup β] (X : ι → α → β)
    (F : {F : Finset ι // F.Nonempty}) : α → β :=
  fun ω ↦ F.1.sup' F.2 (fun i ↦ X i ω)

/-- On any `AddZeroClass β` (covering `ℝ`, `ℝ≥0∞`, and `EReal`), `IsPasteClosedAE` is equivalent to
closure under indicator sums `A.indicator (X i) + Aᶜ.indicator (X j)`. -/
theorem isPasteClosedAE_iff_indicator_add [AddZeroClass β]
    (m : MeasurableSpace α) {_m0 : MeasurableSpace α} (μ : Measure α) (X : ι → α → β) :
    IsPasteClosedAE m μ X ↔
      ∀ (i j : ι) ⦃A : Set α⦄, MeasurableSet[m] A →
        ∃ k : ι, X k =ᵐ[μ] A.indicator (X i) + Aᶜ.indicator (X j) := by
  sorry

/-- Evaluation of a `PasteTree m ι` preserves `m`-measurability (with no additive structure on `β`). -/
theorem PasteTree.measurable_eval [MeasurableSpace β]
    {m : MeasurableSpace α} {X : ι → α → β} (hX : ∀ i, Measurable[m] (X i))
    (t : PasteTree m ι) :
    Measurable[m] (t.eval X) := by
  sorry

variable {m : MeasurableSpace α} [m0 : MeasurableSpace α]

/-- Evaluation of a `PasteTree m ι` preserves `μ`-a.e. measurability on `m ≤ m0`. -/
theorem PasteTree.aemeasurable_eval [MeasurableSpace β]
    (hm : m ≤ m0) {μ : Measure α} {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) (t : PasteTree m ι) :
    AEMeasurable (t.eval X) μ := by
  sorry

/-- **Lattice join from `m`-measurable pasting.** If `X` is `IsPasteClosedAE m μ` and every `X i`
is `m`-a.e. measurable (`AEMeasurable[m] (X i) (μ.trim hm)`), then for every `i, j` some `X k`
equals `X i ⊔ X j` `μ`-almost everywhere (pasting along `{ω | X j ω ≤ X i ω}`). -/
theorem IsPasteClosedAE.exists_ae_eq_sup [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X) (hmX : ∀ i, AEMeasurable (X i) (μ.trim hm)) (i j : ι) :
    ∃ k : ι, X k =ᵐ[μ] X i ⊔ X j := by
  sorry

/-- **Lattice meet from `m`-measurable pasting.** -/
theorem IsPasteClosedAE.exists_ae_eq_inf [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X) (hmX : ∀ i, AEMeasurable (X i) (μ.trim hm)) (i j : ι) :
    ∃ k : ι, X k =ᵐ[μ] X i ⊓ X j := by
  sorry

/-- Every `m`-a.e.-measurable family closed under `m`-measurable pasting is upward-directed in
`≤ᵐ[μ]`. (`m`-measurability of `X` is essential.) -/
theorem IsPasteClosedAE.directed_le [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X) (hmX : ∀ i, AEMeasurable (X i) (μ.trim hm)) :
    Directed (· ≤ᵐ[μ] ·) X := by
  sorry

/-- Every `m`-a.e.-measurable family closed under `m`-measurable pasting is downward-directed. -/
theorem IsPasteClosedAE.directed_ge [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) {μ : Measure α} {X : ι → α → β}
    (hpaste : IsPasteClosedAE m μ X) (hmX : ∀ i, AEMeasurable (X i) (μ.trim hm)) :
    Directed (fun a b ↦ b ≤ᵐ[μ] a) X := by
  sorry

/-- The `PasteTree` hull `(fun t : PasteTree m ι ↦ t.eval X)` is unconditionally closed under
`m`-measurable pasting. -/
theorem isPasteClosedAE_pasteTree_eval (μ : Measure α) (X : ι → α → β) :
    IsPasteClosedAE m μ (fun t : PasteTree m ι ↦ t.eval X) :=
  fun t₁ t₂ _ hA ↦ ⟨.node hA t₁ t₂, EventuallyEq.rfl⟩

/-- When each `X i` is `m`-measurable (`m ≤ m0`), the `PasteTree` hull `t ↦ t.eval X` is
upward-directed in `≤ᵐ[μ]`. -/
theorem directed_le_pasteTree_eval [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) (μ : Measure α)
    {X : ι → α → β} (hX : ∀ i, Measurable[m] (X i)) :
    Directed (· ≤ᵐ[μ] ·) (fun t : PasteTree m ι ↦ t.eval X) := by
  sorry

/-- Closing a family `X` under `m`-measurable pasting (`PasteTree`) does not change `iEssSup`
(complete order). -/
theorem iEssSup_pasteTree_eval_ae_eq [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (hm : m ≤ m0) {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → β} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun t : PasteTree m ι ↦ t.eval X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- Closing a nonempty bounded-above real family `X` under `m`-measurable pasting (`PasteTree`)
does not change `iEssSup`. -/
theorem iEssSup_pasteTree_eval_real_ae_eq [Nonempty ι] (hm : m ≤ m0)
    {μ : Measure α} [SigmaFinite μ] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (fun t : PasteTree m ι ↦ t.eval X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- The finite-supremum closure `finsetSupClosure X` is always upward-directed in `≤ᵐ[μ]`. -/
theorem directed_le_finsetSupClosure [SemilatticeSup β] (μ : Measure α) (X : ι → α → β) :
    Directed (· ≤ᵐ[μ] ·) (finsetSupClosure X) := by
  classical
  intro F G
  refine ⟨⟨F.1 ∪ G.1, F.2.mono Finset.subset_union_left⟩,
    ae_of_all μ fun ω ↦ Finset.sup'_mono (f := fun i ↦ X i ω) Finset.subset_union_left F.2,
    ae_of_all μ fun ω ↦ Finset.sup'_mono (f := fun i ↦ X i ω) Finset.subset_union_right G.2⟩

/-- Closing a nonempty family `X` under finite suprema (`finsetSupClosure`) does not change
`iEssSup` (complete order). -/
theorem iEssSup_finsetSupClosure_ae_eq [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Nonempty ι] {μ : Measure α} [SigmaFinite μ] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (finsetSupClosure X) =ᵐ[μ] iEssSup μ X := by
  sorry

/-- Closing a nonempty bounded-above real family `X` under finite suprema (`finsetSupClosure`)
does not change `iEssSup`. -/
theorem iEssSup_finsetSupClosure_real_ae_eq [Nonempty ι] {μ : Measure α} [SigmaFinite μ]
    {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) :
    iEssSup μ (finsetSupClosure X) =ᵐ[μ] iEssSup μ X := by
  sorry

end Layer3_2

/-! ### §3.3 Monotone convergence, uncountable directed-net Fatou, and dominated convergence -/

section Layer3_3

variable {α β ι : Type*} [MeasurableSpace α]

/-- **Essential limit inferior `essLiminf μ l X`** of an arbitrary family `X : ι → α → β` along a
filter `l : Filter ι`, defined as the essential supremum over `s ∈ l` of the tail essential infima
`iEssInf μ (fun i : s ↦ X i.1)`. Unlike pointwise `Filter.liminf`, each tail essential infimum is
measurable even when `s` is uncountable. -/
def essLiminf [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (l : Filter ι) (X : ι → α → β) : α → β :=
  iEssSup μ (fun s : {s : Set ι // s ∈ l} ↦ iEssInf μ (fun i : s.1 ↦ X i.1))

/-- **Essential limit superior `essLimsup μ l X`** of an arbitrary family `X : ι → α → β` along a
filter `l : Filter ι`, defined as the essential infimum over `s ∈ l` of the tail essential suprema
`iEssSup μ (fun i : s ↦ X i.1)`. -/
def essLimsup [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (l : Filter ι) (X : ι → α → β) : α → β :=
  iEssInf μ (fun s : {s : Set ι // s ∈ l} ↦ iEssSup μ (fun i : s.1 ↦ X i.1))

variable {μ : Measure α} [SigmaFinite μ]

/-- On a countable index type with a **countably generated** filter (in particular `ι = ℕ`,
`l = atTop`), `essLiminf μ l X` agrees `μ`-almost everywhere with pointwise `Filter.liminf`.
(`[l.IsCountablyGenerated]` is essential: a non-principal ultrafilter on `ℕ` yields a counterexample
on fair coin flips.) -/
theorem essLiminf_ae_eq_liminf_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] (l : Filter ι) [l.IsCountablyGenerated] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    essLiminf μ l X =ᵐ[μ] fun ω ↦ Filter.liminf (fun i ↦ X i ω) l := by
  sorry

/-- On a countable index type with a **countably generated** filter, `essLimsup μ l X` agrees
`μ`-almost everywhere with pointwise `Filter.limsup`. -/
theorem essLimsup_ae_eq_limsup_of_countable [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Countable ι] (l : Filter ι) [l.IsCountablyGenerated] {X : ι → α → β}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    essLimsup μ l X =ᵐ[μ] fun ω ↦ Filter.limsup (fun i ↦ X i ω) l := by
  sorry

/-- **Lebesgue monotone convergence for upward-directed families.** For any upward-directed family
`X : ι → α → ℝ≥0∞` of `μ`-a.e. measurable functions on a `σ`-finite measure space, the lower
Lebesgue integral commutes with `iEssSup`. -/
theorem lintegral_iEssSup_eq_iSup_lintegral {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    ∫⁻ ω, iEssSup μ X ω ∂μ = ⨆ i, ∫⁻ ω, X i ω ∂μ := by
  sorry

/-- General inequality `∫⁻ (iEssInf μ X) ∂μ ≤ ⨅ i, ∫⁻ (X i) ∂μ` for arbitrary families. -/
theorem lintegral_iEssInf_le_iInf_lintegral {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    ∫⁻ ω, iEssInf μ X ω ∂μ ≤ ⨅ i, ∫⁻ ω, X i ω ∂μ := by
  sorry

/-- **Downward monotone convergence for downward-directed `ℝ≥0∞` families** possessing at least one
member with finite Lebesgue integral. -/
theorem lintegral_iEssInf_eq_iInf_lintegral [Nonempty ι] {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X)
    (hfin : ∃ i₀ : ι, ∫⁻ ω, X i₀ ω ∂μ ≠ ∞) :
    ∫⁻ ω, iEssInf μ X ω ∂μ = ⨅ i, ∫⁻ ω, X i ω ∂μ := by
  sorry

/-- **Fatou's lemma for arbitrary nets via `essLiminf`.** Because the tail essential infima
`s ↦ iEssInf μ (fun i : s ↦ X i.1)` are upward-directed as `s` shrinks in `l`, Lebesgue monotone
convergence yields `∫⁻ (essLiminf μ l X) ∂μ ≤ liminf_l ∫⁻ (X i) ∂μ` for any filter `l`. -/
theorem lintegral_essLiminf_le_liminf_lintegral (l : Filter ι) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    ∫⁻ ω, essLiminf μ l X ω ∂μ ≤ Filter.liminf (fun i ↦ ∫⁻ ω, X i ω ∂μ) l := by
  sorry

/-- **Reverse Fatou's lemma for arbitrary nets via `essLimsup`** under an integrable `ℝ≥0∞`
dominating function. -/
theorem limsup_lintegral_le_lintegral_essLimsup {l : Filter ι} [l.NeBot] {X : ι → α → ℝ≥0∞}
    {G : α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hG : AEMeasurable G μ)
    (hGfin : ∫⁻ ω, G ω ∂μ ≠ ∞) (hle : ∀ᶠ i in l, X i ≤ᵐ[μ] G) :
    Filter.limsup (fun i ↦ ∫⁻ ω, X i ω ∂μ) l ≤ ∫⁻ ω, essLimsup μ l X ω ∂μ := by
  sorry

/-- **Bochner Beppo Levi criterion for upward-directed real families.** If an upward-directed
nonempty family of `μ`-integrable functions has bounded-above integrals, then `X` is `μ`-a.e.
bounded above, `iEssSup μ X` is `μ`-integrable, and its Bochner integral is `⨆ i, ∫ X i ∂μ`. -/
theorem integrable_and_integral_iEssSup_of_directed [Nonempty ι] {X : ι → α → ℝ}
    (hint : ∀ i, Integrable (X i) μ) (hdir : Directed (· ≤ᵐ[μ] ·) X)
    (hbdd : BddAbove (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    (∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) ∧ Integrable (iEssSup μ X) μ ∧
      ∫ ω, iEssSup μ X ω ∂μ = ⨆ i, ∫ ω, X i ω ∂μ := by
  sorry

/-- **Dual Bochner Beppo Levi criterion for downward-directed real families.** -/
theorem integrable_and_integral_iEssInf_of_directed [Nonempty ι] {X : ι → α → ℝ}
    (hint : ∀ i, Integrable (X i) μ) (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X)
    (hbdd : BddBelow (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    (∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) ∧ Integrable (iEssInf μ X) μ ∧
      ∫ ω, iEssInf μ X ω ∂μ = ⨅ i, ∫ ω, X i ω ∂μ := by
  sorry

/-- **Dominated convergence in `L¹` for uncountable nets via `essLimsup`.** If `X : ι → α → E` is
dominated eventually along `l` by an integrable bound `G` and the essential limit superior of
`‖X i · - X_lim ·‖ₑ` along `l` vanishes `μ`-a.e., then `X i → X_lim` in `L¹(μ)`. -/
theorem tendsto_eLpNorm_one_of_essLimsup_enorm_sub_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} [l.NeBot] {X : ι → α → E} {X_lim : α → E} {G : α → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hlim : AEStronglyMeasurable X_lim μ)
    (hG : Integrable G μ) (hdom : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ G ω)
    (hconv : essLimsup μ l (fun i ω ↦ ‖X i ω - X_lim ω‖ₑ) =ᵐ[μ] 0) :
    Tendsto (fun i ↦ eLpNorm (X i - X_lim) 1 μ) l (𝓝 0) := by
  sorry

/-- **Dominated convergence of Bochner integrals for uncountable nets via `essLimsup`.** -/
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

/-- **Sequential conditional monotone convergence for `MeasureTheory.condLExp`.** -/
theorem condLExp_iSup_of_monotone (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hmono : ∀ n, f n ≤ᵐ[μ] f (n + 1)) :
    μ⁻[fun ω ↦ ⨆ n, f n ω | m] =ᵐ[μ] fun ω ↦ ⨆ n, μ⁻[f n | m] ω := by
  sorry

/-- **Sequential conditional Fatou's lemma for `MeasureTheory.condLExp`.** -/
theorem condLExp_liminf_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    μ⁻[fun ω ↦ Filter.liminf (fun n ↦ f n ω) atTop | m] ≤ᵐ[μ]
      fun ω ↦ Filter.liminf (fun n ↦ μ⁻[f n | m] ω) atTop := by
  sorry

/-- **Pulling an `m`-measurable indicator out of `MeasureTheory.condLExp`.** -/
theorem condLExp_indicator (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {A : Set α} (hA : MeasurableSet[m] A) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    μ⁻[A.indicator f | m] =ᵐ[μ] A.indicator (μ⁻[f | m]) := by
  sorry

/-- **General `condLExp` super-commutation with `iEssSup`.** For any family `X : ι → α → ℝ≥0∞` of
`μ`-a.e. measurable functions, the essential supremum of the conditional Lebesgue expectations is
`μ`-almost everywhere at most the conditional Lebesgue expectation of `iEssSup μ X`. -/
theorem iEssSup_condLExp_le_condLExp_iEssSup [SigmaFinite μ] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    iEssSup μ (fun i ↦ μ⁻[X i | m]) ≤ᵐ[μ] μ⁻[iEssSup μ X | m] := by
  sorry

/-- **General `condLExp` sub-commutation with `iEssInf`.** -/
theorem condLExp_iEssInf_le_iEssInf_condLExp [SigmaFinite μ] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) :
    μ⁻[iEssInf μ X | m] ≤ᵐ[μ] iEssInf μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- **General Bochner `condExp` super-commutation with `iEssSup`.** Both `∀ i, Integrable (X i) μ`
and `Integrable (iEssSup μ X) μ` are required so that `MeasureTheory.condExp` never hits its `0`
junk value on non-integrable inputs. -/
theorem iEssSup_condExp_le_condExp_iEssSup [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y) (hintSup : Integrable (iEssSup μ X) μ) :
    iEssSup μ (fun i ↦ μ[X i | m]) ≤ᵐ[μ] μ[iEssSup μ X | m] := by
  sorry

/-- **General Bochner `condExp` sub-commutation with `iEssInf`.** -/
theorem condExp_iEssInf_le_iEssInf_condExp [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, Y ≤ᵐ[μ] X i) (hintInf : Integrable (iEssInf μ X) μ) :
    μ[iEssInf μ X | m] ≤ᵐ[μ] iEssInf μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- **General relative conditional expectation inequality (`TauCeti.IsRelativeCondExp`, covering
`Lp ℝ ∞ μ` on infinite `σ`-finite measure spaces).** If each `g i` is a relative conditional
expectation of `X i` and `gSup` is a relative conditional expectation of `iEssSup μ X` (all
`m`-`σ`-integrable), then `iEssSup μ g ≤ᵐ[μ] gSup`. -/
theorem iEssSup_le_of_isRelativeCondExp [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    {X g : ι → α → ℝ} {gSup : α → ℝ}
    (hσ : ∀ i, TauCeti.SigmaIntegrable m (X i) μ)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hσSup : TauCeti.SigmaIntegrable m (iEssSup μ X) μ)
    (hg : ∀ i, TauCeti.IsRelativeCondExp hm μ (X i) (g i))
    (hgSup : TauCeti.IsRelativeCondExp hm μ (iEssSup μ X) gSup) :
    iEssSup μ g ≤ᵐ[μ] gSup := by
  sorry

end Layer4_1

/-! ### §4.2 Exact commutation for directed families (`condLExp`, `condExpKernel`, `condExp`, `IsRelativeCondExp`) -/

section Layer4_2

variable {α ι : Type*} {m : MeasurableSpace α} [m0 : MeasurableSpace α] {μ : Measure α}

/-- **Exact commutation of `condLExp` and `iEssSup` for upward-directed `ℝ≥0∞` families.** -/
theorem condLExp_iEssSup_ae_eq [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    μ⁻[iEssSup μ X | m] =ᵐ[μ] iEssSup μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- **Exact commutation of `condLExp` and `iEssInf` for downward-directed `ℝ≥0∞` families** under a
member with `μ`-almost everywhere finite conditional Lebesgue expectation (in particular when
`∫⁻ X i₀ ∂μ ≠ ∞`). -/
theorem condLExp_iEssInf_ae_eq [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X) (hfin : ∃ i₀ : ι, ∀ᵐ ω ∂μ, μ⁻[X i₀ | m] ω ≠ ∞) :
    μ⁻[iEssInf μ X | m] =ᵐ[μ] iEssInf μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- **Bridge between `MeasureTheory.condLExp` and `ProbabilityTheory.condExpKernel`** on a standard
Borel finite measure space: `μ⁻[X | m]` agrees `μ`-almost everywhere with integration of `X` against
`condExpKernel μ m`. -/
theorem condLExp_ae_eq_lintegral_condExpKernel [StandardBorelSpace α] [IsFiniteMeasure μ]
    (hm : m ≤ m0) {X : α → ℝ≥0∞} (hX : AEMeasurable X μ) :
    μ⁻[X | m] =ᵐ[μ] fun ω ↦ ∫⁻ y, X y ∂condExpKernel μ m ω := by
  sorry

/-- **Kernel version of upward-directed `iEssSup` commutation** on a standard Borel finite measure
space (`ProbabilityTheory.condExpKernel`). -/
theorem lintegral_condExpKernel_iEssSup_ae_eq [StandardBorelSpace α] [IsFiniteMeasure μ]
    [Nonempty ι] (hm : m ≤ m0) {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X) :
    (fun ω ↦ ∫⁻ y, iEssSup μ X y ∂condExpKernel μ m ω) =ᵐ[μ]
      iEssSup μ (fun i ω ↦ ∫⁻ y, X i y ∂condExpKernel μ m ω) := by
  sorry

/-- **Exact commutation of Bochner `condExp` and `iEssSup` for upward-directed integrable families
with bounded-above integrals.** Integrability of `iEssSup μ X` is deduced rather than assumed. -/
theorem condExp_iEssSup_ae_eq_of_bddAbove_integral [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X)
    (hbddInt : BddAbove (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    Integrable (iEssSup μ X) μ ∧
      μ[iEssSup μ X | m] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- **Exact commutation of Bochner `condExp` and `iEssSup` under an `L¹` lower bound and an
integrable essential supremum.** Integrability of each individual `X i` is deduced from the
sandwich `W ≤ᵐ[μ] X i ≤ᵐ[μ] iEssSup μ X` rather than assumed. -/
theorem condExp_iEssSup_ae_eq_of_l1_lowerBound [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hdir : Directed (· ≤ᵐ[μ] ·) X)
    (hlow : ∃ W : α → ℝ, Integrable W μ ∧ ∀ i, W ≤ᵐ[μ] X i)
    (hbdd : ∃ Y : α → ℝ, ∀ i, X i ≤ᵐ[μ] Y)
    (hintSup : Integrable (iEssSup μ X) μ) :
    (∀ i, Integrable (X i) μ) ∧
      μ[iEssSup μ X | m] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- **Exact commutation of Bochner `condExp` and `iEssInf` for downward-directed integrable real
families with bounded-below integrals.** -/
theorem condExp_iEssInf_ae_eq_of_bddBelow_integral [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hdir : Directed (fun a b ↦ b ≤ᵐ[μ] a) X)
    (hbddInt : BddBelow (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    Integrable (iEssInf μ X) μ ∧
      μ[iEssInf μ X | m] =ᵐ[μ] iEssInf μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- **Exact commutation of `TauCeti.IsRelativeCondExp` with `iEssSup`** for upward-directed
`m`-`σ`-integrable real families (including order-bounded upward-directed families in `Lp ℝ ∞ μ` on
infinite `σ`-finite measure spaces, without ambient integrability). -/
theorem isRelativeCondExp_iEssSup [SigmaFinite μ] [Nonempty ι] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X g : ι → α → ℝ}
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

/-- **Pasting stability of `condLExp`.** If `X : ι → α → ℝ≥0∞` is closed under `m`-measurable
pasting (even when the `X i` themselves are not `m`-measurable), then the conditioned family
`i ↦ μ⁻[X i | m]` is closed under `m`-measurable pasting. -/
theorem IsPasteClosedAE.condLExp (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    IsPasteClosedAE m μ (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- **Upward-directedness of conditioned paste-closed `ℝ≥0∞` families.** Even when `X` is not
`m`-measurable (and thus not itself upward-directed), `IsPasteClosedAE m μ X` makes
`i ↦ μ⁻[X i | m]` both `m`-measurable and `IsPasteClosedAE m μ`, hence upward-directed in
`≤ᵐ[μ]`. -/
theorem IsPasteClosedAE.directed_condLExp_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    Directed (· ≤ᵐ[μ] ·) (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- **Pasting stability of Bochner `condExp`.** If `X : ι → α → ℝ` is `μ`-integrable and closed
under `m`-measurable pasting, then `i ↦ μ[X i | m]` is closed under `m`-measurable pasting. -/
theorem IsPasteClosedAE.condExp (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    IsPasteClosedAE m μ (fun i ↦ μ[X i | m]) := by
  sorry

/-- **Upward-directedness of conditioned paste-closed real families.** Key mechanism for optimal
stopping: `τ ↦ stoppedValue Y τ` is `𝓕 n`-paste-closed (though not `𝓕 n`-measurable), so
`τ ↦ μ[stoppedValue Y τ | 𝓕 n]` is upward-directed in `≤ᵐ[μ]`. -/
theorem IsPasteClosedAE.directed_condExp_le (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (hpaste : IsPasteClosedAE m μ X) :
    Directed (· ≤ᵐ[μ] ·) (fun i ↦ μ[X i | m]) := by
  sorry

/-- `condLExp` commutes `μ`-almost everywhere with evaluation of an `m`-measurable `PasteTree`. -/
theorem condLExp_pasteTree_eval_ae_eq (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) μ) (t : PasteTree m ι) :
    μ⁻[t.eval X | m] =ᵐ[μ] t.eval (fun i ↦ μ⁻[X i | m]) := by
  sorry

/-- Bochner `condExp` commutes `μ`-almost everywhere with evaluation of an `m`-measurable
`PasteTree`. -/
theorem condExp_pasteTree_eval_ae_eq (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {X : ι → α → ℝ} (hint : ∀ i, Integrable (X i) μ) (t : PasteTree m ι) :
    μ[t.eval X | m] =ᵐ[μ] t.eval (fun i ↦ μ[X i | m]) := by
  sorry

/-- **Dynamic programming principle (tower law for `iEssSup` and `condLExp`).** If `m₁ ≤ m₂ ≤ m0`
and `X : ι → α → ℝ≥0∞` is closed under `m₂`-measurable pasting, then conditioning the `m₂`-value
function `iEssSup μ (fun i ↦ μ⁻[X i | m₂])` on the coarser `σ`-algebra `m₁` yields the `m₁`-value
function `iEssSup μ (fun i ↦ μ⁻[X i | m₁])`. -/
theorem condLExp_iEssSup_condLExp_ae_eq [SigmaFinite μ] [Nonempty ι]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0) [SigmaFinite (μ.trim (hm₁₂.trans hm₂))]
    [SigmaFinite (μ.trim hm₂)] {X : ι → α → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) μ) (hpaste : IsPasteClosedAE m₂ μ X) :
    μ⁻[iEssSup μ (fun i ↦ μ⁻[X i | m₂]) | m₁] =ᵐ[μ] iEssSup μ (fun i ↦ μ⁻[X i | m₁]) := by
  sorry

/-- **Dynamic programming principle (tower law for `iEssSup` and Bochner `condExp`).** If
`m₁ ≤ m₂ ≤ m0`, `X : ι → α → ℝ` is `μ`-integrable and closed under `m₂`-measurable pasting, and the
expectations are bounded above, then `iEssSup μ (fun i ↦ μ[X i | m₂])` is `μ`-integrable and its
`m₁`-conditional expectation equals `iEssSup μ (fun i ↦ μ[X i | m₁])`. -/
theorem condExp_iEssSup_condExp_ae_eq [SigmaFinite μ] [Nonempty ι]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0) [SigmaFinite (μ.trim (hm₁₂.trans hm₂))]
    [SigmaFinite (μ.trim hm₂)] {X : ι → α → ℝ}
    (hint : ∀ i, Integrable (X i) μ) (hpaste : IsPasteClosedAE m₂ μ X)
    (hbddInt : BddAbove (Set.range fun i ↦ ∫ ω, X i ω ∂μ)) :
    Integrable (iEssSup μ (fun i ↦ μ[X i | m₂])) μ ∧
      μ[iEssSup μ (fun i ↦ μ[X i | m₂]) | m₁] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m₁]) := by
  sorry

end Layer4_3

/-! ## Layer 5: Infinite-horizon discrete-time Snell envelope and optimal stopping -/

/-! ### §5.1 Stopping-time families, infinite-horizon Snell envelopes, and Bellman equation -/

section Layer5_1

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Stopping times of `𝓕` taking values in `[n, N]` for some deterministic horizon `N : ℕ`. -/
abbrev BoundedStoppingTimeFrom (𝓕 : Filtration ℕ m0) (n : ℕ) :=
  {τ : Ω → WithTop ℕ //
    IsStoppingTime 𝓕 τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ ∃ N : ℕ, ∀ ω, τ ω ≤ (N : WithTop ℕ)}

/-- Deterministic stopping time constantly equal to `N ≥ n`, as an element of
`BoundedStoppingTimeFrom 𝓕 n`. -/
def BoundedStoppingTimeFrom.const (𝓕 : Filtration ℕ m0) {n N : ℕ} (hnN : n ≤ N) :
    BoundedStoppingTimeFrom 𝓕 n :=
  ⟨fun _ ↦ (N : WithTop ℕ), isStoppingTime_const 𝓕 N,
    fun _ ↦ WithTop.coe_le_coe.mpr hnN, N, fun _ ↦ le_rfl⟩

instance instNonemptyBoundedStoppingTimeFrom (𝓕 : Filtration ℕ m0) (n : ℕ) :
    Nonempty (BoundedStoppingTimeFrom 𝓕 n) :=
  ⟨BoundedStoppingTimeFrom.const 𝓕 le_rfl⟩

/-- Inclusion of `BoundedStoppingTimeFrom 𝓕 n` into `TauCeti.FiniteHorizonStoppingTime 𝓕` (the index
type of `TauCeti.IsClassD`). -/
def BoundedStoppingTimeFrom.toFiniteHorizonStoppingTime {𝓕 : Filtration ℕ m0} {n : ℕ}
    (τ : BoundedStoppingTimeFrom 𝓕 n) : TauCeti.FiniteHorizonStoppingTime 𝓕 :=
  ⟨τ.1, τ.2.1, τ.2.2.2⟩

open scoped Classical in
/-- **`𝓕 n`-measurable pasting of bounded stopping times from `n`**, constructed via
`MeasureTheory.IsStoppingTime.piecewise`. On `A ∈ 𝓕 n` follows `τ₁`, on `Aᶜ` follows `τ₂`; remains
a stopping time in `[n, max N₁ N₂]`. -/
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

/-- Stopping times of `𝓕` bounded below by `n` and `μ`-almost surely finite (`τ < ⊤` a.s.). -/
abbrev AFiniteStoppingTimeFrom (𝓕 : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :=
  {τ : Ω → WithTop ℕ //
    IsStoppingTime 𝓕 τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ ∀ᵐ ω ∂μ, τ ω < ⊤}

/-- Inclusion of `BoundedStoppingTimeFrom 𝓕 n` into `AFiniteStoppingTimeFrom 𝓕 μ n`. -/
def BoundedStoppingTimeFrom.toAFinite {𝓕 : Filtration ℕ m0} (μ : Measure Ω) {n : ℕ}
    (τ : BoundedStoppingTimeFrom 𝓕 n) : AFiniteStoppingTimeFrom 𝓕 μ n :=
  ⟨τ.1, τ.2.1, τ.2.2.1,
    let ⟨N, hN⟩ := τ.2.2.2
    ae_of_all μ fun ω ↦ (hN ω).trans_lt (WithTop.coe_lt_top N)⟩

instance instNonemptyAFiniteStoppingTimeFrom (𝓕 : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    Nonempty (AFiniteStoppingTimeFrom 𝓕 μ n) :=
  ⟨(BoundedStoppingTimeFrom.const 𝓕 le_rfl).toAFinite μ⟩

/-- Admissible `μ`-a.s.-finite stopping times `τ ≥ n` at which `stoppedValue Y τ` is `μ`-integrable
(Ferguson's class `C_n`, avoiding `MeasureTheory.condExp`'s `0` junk value on non-integrable
stopped rewards). -/
abbrev IntegrableStoppingTimeFrom (𝓕 : Filtration ℕ m0) (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :=
  {τ : Ω → WithTop ℕ //
    IsStoppingTime 𝓕 τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧
      (∀ᵐ ω ∂μ, τ ω < ⊤) ∧ Integrable (stoppedValue Y τ) μ}

/-- Every bounded stopping time from `n` belongs to `IntegrableStoppingTimeFrom 𝓕 μ Y n` whenever
each `Y k` is `μ`-integrable. -/
def BoundedStoppingTimeFrom.toIntegrable {𝓕 : Filtration ℕ m0} {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hint : ∀ k, Integrable (Y k) μ)
    (τ : BoundedStoppingTimeFrom 𝓕 n) : IntegrableStoppingTimeFrom 𝓕 μ Y n :=
  ⟨τ.1, τ.2.1, τ.2.2.1,
    let ⟨N, hN⟩ := τ.2.2.2
    ⟨ae_of_all μ fun ω ↦ (hN ω).trans_lt (WithTop.coe_lt_top N),
     integrable_stoppedValue ℕ τ.2.1 hint hN⟩⟩

/-- **Infinite-horizon discrete-time Snell envelope `snellEnvelopeInf μ 𝓕 Y`** over bounded stopping
times (`BoundedStoppingTimeFrom 𝓕 n`, Neveu *Discrete-Parameter Martingales* §VI-1):
`Z_n = ess sup_{τ ∈ 𝒯_n^b} E[Y_τ | 𝓕_n]`. Because `iEssSup` preserves sub-`σ`-algebra strong
measurability (`stronglyMeasurable_iEssSup_of_le`), `snellEnvelopeInf μ 𝓕 Y` is automatically
`StronglyAdapted 𝓕`. -/
def snellEnvelopeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  iEssSup μ (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ μ[stoppedValue Y τ.1 | 𝓕 n])

/-- **Infinite-horizon Snell envelope `snellEnvelopeFin μ 𝓕 Y`** over all integrable `μ`-a.s.-finite
stopping times `τ ≥ n` (`IntegrableStoppingTimeFrom 𝓕 μ Y n`, Ferguson *Optimal Stopping and
Applications* Ch. 3). Coincides `μ`-almost everywhere with `snellEnvelopeInf` under
`TauCeti.IsClassD Y 𝓕 μ` or an `L¹` lower bound on `Y`, and strictly exceeds `snellEnvelopeInf` for
stopped random walks without a lower bound. -/
def snellEnvelopeFin (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  iEssSup μ (fun τ : IntegrableStoppingTimeFrom 𝓕 μ Y n ↦ μ[stoppedValue Y τ.1 | 𝓕 n])

section Properties

variable {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}

/-- `snellEnvelopeInf μ 𝓕 Y` is unconditionally `StronglyAdapted 𝓕` (no completeness assumption on
`𝓕` is needed). -/
theorem stronglyAdapted_snellEnvelopeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) :
    StronglyAdapted 𝓕 (snellEnvelopeInf μ 𝓕 Y) :=
  fun n ↦ stronglyMeasurable_iEssSup_of_le (𝓕.le n) μ fun _ ↦ stronglyMeasurable_condExp

/-- `snellEnvelopeFin μ 𝓕 Y` is unconditionally `StronglyAdapted 𝓕`. -/
theorem stronglyAdapted_snellEnvelopeFin (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) :
    StronglyAdapted 𝓕 (snellEnvelopeFin μ 𝓕 Y) :=
  fun n ↦ stronglyMeasurable_iEssSup_of_le (𝓕.le n) μ fun _ ↦ stronglyMeasurable_condExp

open scoped Classical in
/-- Stopping `Y` at `BoundedStoppingTimeFrom.paste τ₁ τ₂ hA` pastes the stopped values along `A`. -/
theorem stoppedValue_boundedStoppingTimeFrom_paste {n : ℕ}
    (τ₁ τ₂ : BoundedStoppingTimeFrom 𝓕 n) {A : Set Ω} (hA : MeasurableSet[𝓕 n] A) :
    stoppedValue Y (τ₁.paste τ₂ hA).1 = A.piecewise (stoppedValue Y τ₁.1) (stoppedValue Y τ₂.1) := by
  ext ω
  by_cases hω : ω ∈ A
  · simp [BoundedStoppingTimeFrom.paste, stoppedValue, Set.piecewise_eq_of_mem _ _ _ hω]
  · simp [BoundedStoppingTimeFrom.paste, stoppedValue, Set.piecewise_eq_of_notMem _ _ _ hω]

/-- Stopped rewards over `BoundedStoppingTimeFrom 𝓕 n` are closed under `𝓕 n`-measurable pasting. -/
theorem isPasteClosedAE_stoppedValue_boundedStoppingTimeFrom (μ : Measure Ω)
    (𝓕 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (n : ℕ) :
    IsPasteClosedAE (𝓕 n) μ (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ stoppedValue Y τ.1) :=
  fun τ₁ τ₂ _ hA ↦
    ⟨τ₁.paste τ₂ hA, by dsimp only; rw [stoppedValue_boundedStoppingTimeFrom_paste]⟩

/-- Conditional expected rewards `τ ↦ μ[stoppedValue Y τ.1 | 𝓕 n]` over `BoundedStoppingTimeFrom 𝓕 n`
form an upward-directed family in `≤ᵐ[μ]`. -/
theorem directed_condExp_boundedStoppingTimeFrom [SigmaFiniteFiltration μ 𝓕]
    (hint : ∀ k, Integrable (Y k) μ) (n : ℕ) :
    Directed (· ≤ᵐ[μ] ·)
      (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ μ[stoppedValue Y τ.1 | 𝓕 n]) := by
  sorry

/-- **Integrability and expectation identity for `snellEnvelopeInf`.** Under boundedness of
`sup_{τ ∈ 𝒯_0^b} E[Y_τ]`, `snellEnvelopeInf μ 𝓕 Y n` is `μ`-integrable for every `n` and its
expectation equals `⨆ τ : BoundedStoppingTimeFrom 𝓕 n, ∫ stoppedValue Y τ.1 ∂μ`. -/
theorem integrable_and_integral_snellEnvelopeInf [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    Integrable (snellEnvelopeInf μ 𝓕 Y n) μ ∧
      ∫ ω, snellEnvelopeInf μ 𝓕 Y n ω ∂μ =
        ⨆ τ : BoundedStoppingTimeFrom 𝓕 n, ∫ ω, stoppedValue Y τ.1 ω ∂μ := by
  sorry

/-- `snellEnvelopeInf μ 𝓕 Y` dominates the reward process `Y` `μ`-almost everywhere at every time
`n`. -/
theorem le_snellEnvelopeInf_ae [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    Y n ≤ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n := by
  sorry

/-- **Supermartingale property of `snellEnvelopeInf`.** -/
theorem supermartingale_snellEnvelopeInf [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ)) :
    Supermartingale (snellEnvelopeInf μ 𝓕 Y) 𝓕 μ := by
  sorry

/-- **Least dominating supermartingale characterization of `snellEnvelopeInf`.** Every
supermartingale `V` dominating `Y` `μ`-almost everywhere from time `n` onward dominates
`snellEnvelopeInf μ 𝓕 Y n` `μ`-almost everywhere. -/
theorem snellEnvelopeInf_le_of_supermartingale [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hint : ∀ k, Integrable (Y k) μ) {V : ℕ → Ω → ℝ} (hV : Supermartingale V 𝓕 μ)
    {n : ℕ} (hYV : ∀ k ≥ n, Y k ≤ᵐ[μ] V k) :
    snellEnvelopeInf μ 𝓕 Y n ≤ᵐ[μ] V n := by
  sorry

/-- **Infinite-horizon Bellman / Wald–Bellman optimality equation.** -/
theorem snellEnvelopeInf_ae_eq_sup_condExp [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    snellEnvelopeInf μ 𝓕 Y n =ᵐ[μ] Y n ⊔ μ[snellEnvelopeInf μ 𝓕 Y (n + 1) | 𝓕 n] := by
  sorry

/-- Tau Ceti's finite-horizon Snell envelopes `TauCeti.snellEnvelope μ 𝓕 Y N n` are monotone
nondecreasing in the horizon `N` for `N ≥ n`. -/
theorem snellEnvelope_mono_horizon [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    {n N₁ N₂ : ℕ} (hn : n ≤ N₁) (hN : N₁ ≤ N₂) :
    TauCeti.snellEnvelope μ 𝓕 Y N₁ n ≤ᵐ[μ] TauCeti.snellEnvelope μ 𝓕 Y N₂ n := by
  sorry

/-- **Monotone `μ`-a.e. convergence of `TauCeti.snellEnvelope` to `snellEnvelopeInf`** as the
horizon `N → ∞` (Neveu Proposition VI-1-2). -/
theorem ae_tendsto_snellEnvelope_snellEnvelopeInf [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ TauCeti.snellEnvelope μ 𝓕 Y N n ω) atTop
      (𝓝 (snellEnvelopeInf μ 𝓕 Y n ω)) := by
  sorry

/-- **`L¹` convergence of `TauCeti.snellEnvelope` to `snellEnvelopeInf`** as `N → ∞`. -/
theorem tendsto_eLpNorm_one_snellEnvelope_snellEnvelopeInf [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    Tendsto
      (fun N ↦ eLpNorm (TauCeti.snellEnvelope μ 𝓕 Y N n - snellEnvelopeInf μ 𝓕 Y n) 1 μ)
      atTop (𝓝 0) := by
  sorry

/-- **Finite-horizon specialization.** When `Y` is stationary from horizon `N₀` onward
(`Y k =ᵐ[μ] Y N₀` for `k ≥ N₀`), `snellEnvelopeInf μ 𝓕 Y n` agrees `μ`-almost everywhere with
`TauCeti.snellEnvelope μ 𝓕 Y N₀ n` for all `n ≤ N₀`. -/
theorem snellEnvelopeInf_ae_eq_snellEnvelope_of_stationary [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    {N₀ : ℕ} (hstat : ∀ k ≥ N₀, Y k =ᵐ[μ] Y N₀) {n : ℕ} (hn : n ≤ N₀) :
    snellEnvelopeInf μ 𝓕 Y n =ᵐ[μ] TauCeti.snellEnvelope μ 𝓕 Y N₀ n := by
  sorry

/-- An integrable dominating envelope `|Y k| ≤ᵐ[μ] G` implies `TauCeti.IsClassD Y 𝓕 μ`. -/
theorem isClassD_of_ae_abs_le [IsFiniteMeasure μ] (hY : StronglyAdapted 𝓕 Y)
    {G : Ω → ℝ} (hG : Integrable G μ) (hdom : ∀ k, ∀ᵐ ω ∂μ, |Y k ω| ≤ G ω) :
    TauCeti.IsClassD Y 𝓕 μ := by
  sorry

/-- Under `TauCeti.IsClassD Y 𝓕 μ` on a finite measure space, the stopped values over all
`μ`-a.s.-finite stopping times (`AFiniteStoppingTimeFrom 𝓕 μ n`, as well as
`BoundedStoppingTimeFrom 𝓕 n` via `toFiniteHorizonStoppingTime`) are uniformly integrable and have
bounded-above expectations. -/
theorem IsClassD.uniformIntegrable_afiniteStoppingTimeFrom [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) (n : ℕ) :
    UniformIntegrable
      (fun τ : AFiniteStoppingTimeFrom 𝓕 μ n ↦ stoppedValue Y τ.1) 1 μ ∧
    UniformIntegrable
      (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦
        stoppedValue Y (BoundedStoppingTimeFrom.toFiniteHorizonStoppingTime τ).1) 1 μ ∧
    BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ) := by
  sorry

/-- Inclusion `BoundedStoppingTimeFrom.toIntegrable` embeds bounded stopping times into
`IntegrableStoppingTimeFrom`, so `snellEnvelopeInf` is `μ`-almost everywhere at most
`snellEnvelopeFin` whenever `IntegrableStoppingTimeFrom` has a `μ`-a.e. upper bound on conditional
expectations. -/
theorem snellEnvelopeInf_ae_le_snellEnvelopeFin [SigmaFinite μ]
    (hint : ∀ k, Integrable (Y k) μ) (n : ℕ)
    (hbdd : ∃ W : Ω → ℝ, ∀ τ : IntegrableStoppingTimeFrom 𝓕 μ Y n,
      μ[stoppedValue Y τ.1 | 𝓕 n] ≤ᵐ[μ] W) :
    (∀ τ : BoundedStoppingTimeFrom 𝓕 n, (τ.toIntegrable hint).1 = τ.1) ∧
      snellEnvelopeInf μ 𝓕 Y n ≤ᵐ[μ] snellEnvelopeFin μ 𝓕 Y n := by
  sorry

/-- Under `TauCeti.IsClassD Y 𝓕 μ` on a finite measure space, every `μ`-a.s.-finite stopping time
has `μ`-integrable stopped value `stoppedValue Y τ`, and `snellEnvelopeFin` agrees `μ`-almost
everywhere with `snellEnvelopeInf`. -/
theorem snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_isClassD [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) (n : ℕ) :
    (∀ τ : AFiniteStoppingTimeFrom 𝓕 μ n, Integrable (stoppedValue Y τ.1) μ) ∧
      snellEnvelopeFin μ 𝓕 Y n =ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n := by
  sorry

/-- Under an `L¹` lower bound `W ≤ᵐ[μ] Y k` (in particular for nonnegative rewards `0 ≤ᵐ[μ] Y k`)
and bounded supremum of bounded-stopping-time expectations, every `μ`-a.s.-finite stopping time `τ`
has `μ`-integrable stopped value with `μ[stoppedValue Y τ | 𝓕 n] ≤ᵐ[μ] snellEnvelopeInf μ 𝓕 Y n`,
and `snellEnvelopeFin` agrees `μ`-almost everywhere with `snellEnvelopeInf`. -/
theorem snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_l1_lowerBound [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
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

/-- **Predictable nondecreasing Doob compensator `A` of `snellEnvelopeInf μ 𝓕 Y`**
(`Z = M - A`, `A_0 = 0`), defined as `MeasureTheory.predictablePart (-snellEnvelopeInf μ 𝓕 Y) 𝓕 μ`. -/
def snellCompensator (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  predictablePart (-snellEnvelopeInf μ 𝓕 Y) 𝓕 μ

/-- **Martingale component `M` in the Doob decomposition `Z = M - A` of `snellEnvelopeInf`.** -/
def snellMartingale (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  snellEnvelopeInf μ 𝓕 Y + snellCompensator μ 𝓕 Y

/-- **`ε`-optimal hitting time `τ_n^ε = inf {k ≥ n : Z_k - Y_k ≤ ε}`** via
`MeasureTheory.hittingAfter`. -/
def epsOptimalStoppingTime (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (ε : ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellEnvelopeInf μ 𝓕 Y k ω - Y k ω) (Set.Iic ε) n

/-- **Infinite-horizon first meeting time `τ_n^* = inf {k ≥ n : Z_k - Y_k ≤ 0}`** for
`snellEnvelopeInf`. Using `Set.Iic 0` yields a genuine `IsStoppingTime 𝓕` without completeness of
`𝓕`, while agreeing `μ`-almost everywhere with hitting `{0}` since `Y_k ≤ᵐ[μ] Z_k`. -/
def optimalStoppingTimeInf (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellEnvelopeInf μ 𝓕 Y k ω - Y k ω) (Set.Iic 0) n

/-- **Infinite-horizon first meeting time for `snellEnvelopeFin`** (Ferguson Ch. 3). -/
def optimalStoppingTimeFin (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ snellEnvelopeFin μ 𝓕 Y k ω - Y k ω) (Set.Iic 0) n

section Properties

variable {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}

/-- `epsOptimalStoppingTime μ 𝓕 Y ε n` is a stopping time whenever `Y` is `StronglyAdapted 𝓕`
(no `[𝓕.IsComplete μ]` hypothesis needed). -/
theorem isStoppingTime_epsOptimalStoppingTime (hY : StronglyAdapted 𝓕 Y) (ε : ℝ) (n : ℕ) :
    IsStoppingTime 𝓕 (epsOptimalStoppingTime μ 𝓕 Y ε n) := by
  sorry

/-- `optimalStoppingTimeInf μ 𝓕 Y n` is a stopping time whenever `Y` is `StronglyAdapted 𝓕`. -/
theorem isStoppingTime_optimalStoppingTimeInf (hY : StronglyAdapted 𝓕 Y) (n : ℕ) :
    IsStoppingTime 𝓕 (optimalStoppingTimeInf μ 𝓕 Y n) :=
  isStoppingTime_epsOptimalStoppingTime hY 0 n

/-- `optimalStoppingTimeFin μ 𝓕 Y n` is a stopping time whenever `Y` is `StronglyAdapted 𝓕`. -/
theorem isStoppingTime_optimalStoppingTimeFin (hY : StronglyAdapted 𝓕 Y) (n : ℕ) :
    IsStoppingTime 𝓕 (optimalStoppingTimeFin μ 𝓕 Y n) := by
  sorry

/-- `optimalStoppingTimeInf μ 𝓕 Y n` agrees `μ`-almost everywhere with the exact meeting time
`hittingAfter (snellEnvelopeInf μ 𝓕 Y - Y) {0} n`. -/
theorem optimalStoppingTimeInf_ae_eq_hittingAfter_zero [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    (n : ℕ) :
    optimalStoppingTimeInf μ 𝓕 Y n =ᵐ[μ]
      hittingAfter (fun k ω ↦ snellEnvelopeInf μ 𝓕 Y k ω - Y k ω) {0} n := by
  sorry

/-- `epsOptimalStoppingTime μ 𝓕 Y ε n` is antitone in `ε`: larger `ε` stops earlier. -/
theorem epsOptimalStoppingTime_anti {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (n : ℕ) (ω : Ω) :
    epsOptimalStoppingTime μ 𝓕 Y ε₂ n ω ≤ epsOptimalStoppingTime μ 𝓕 Y ε₁ n ω := by
  sorry

/-- Pointwise Doob decomposition `Z_n = M_n - A_n` with `A_0 = 0`, `A` strongly predictable and
`μ`-a.e. nondecreasing, and `M` a martingale. -/
theorem doob_decomposition_snellEnvelopeInf [SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ)) :
    snellCompensator μ 𝓕 Y 0 = 0 ∧
      IsStronglyPredictable 𝓕 (snellCompensator μ 𝓕 Y) ∧
      (∀ᵐ ω ∂μ, Monotone (snellCompensator μ 𝓕 Y · ω)) ∧
      Martingale (snellMartingale μ 𝓕 Y) 𝓕 μ ∧
      snellEnvelopeInf μ 𝓕 Y = snellMartingale μ 𝓕 Y - snellCompensator μ 𝓕 Y := by
  sorry

/-- **Complementary slackness of the Snell compensator (Neveu Proposition VI-1-3).** Before the
first meeting time `optimalStoppingTimeInf μ 𝓕 Y n`, the predictable compensator `snellCompensator`
does not increase. -/
theorem snellCompensator_succ_ae_eq_of_lt_optimalStoppingTimeInf [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {n k : ℕ} (hnk : n ≤ k) :
    ∀ᵐ ω ∂μ, (k : WithTop ℕ) < optimalStoppingTimeInf μ 𝓕 Y n ω →
      snellCompensator μ 𝓕 Y (k + 1) ω = snellCompensator μ 𝓕 Y k ω := by
  sorry

/-- **Stopped martingale property before the first meeting time (Neveu Proposition VI-1-3).** For
every `n`, stopping `snellEnvelopeInf μ 𝓕 Y` at `optimalStoppingTimeInf μ 𝓕 Y n` satisfies the
martingale conditional expectation identity for all `k₂ ≥ k₁ ≥ n`. -/
theorem condExp_stoppedProcess_snellEnvelopeInf_optimalStoppingTimeInf [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {n k₁ k₂ : ℕ} (hnk : n ≤ k₁) (hk : k₁ ≤ k₂) :
    μ[stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (optimalStoppingTimeInf μ 𝓕 Y n) k₂ | 𝓕 k₁] =ᵐ[μ]
      stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (optimalStoppingTimeInf μ 𝓕 Y n) k₁ := by
  sorry

/-- Stopped martingale property for `epsOptimalStoppingTime` (`ε ≥ 0`). -/
theorem condExp_stoppedProcess_snellEnvelopeInf_epsOptimalStoppingTime [SigmaFinite μ]
    [SigmaFiniteFiltration μ 𝓕] (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {ε : ℝ} (hε : 0 ≤ ε) {n k₁ k₂ : ℕ} (hnk : n ≤ k₁) (hk : k₁ ≤ k₂) :
    μ[stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (epsOptimalStoppingTime μ 𝓕 Y ε n) k₂ | 𝓕 k₁] =ᵐ[μ]
      stoppedProcess (snellEnvelopeInf μ 𝓕 Y) (epsOptimalStoppingTime μ 𝓕 Y ε n) k₁ := by
  sorry

/-- For every `ε > 0` on a finite measure space, `epsOptimalStoppingTime μ 𝓕 Y ε n` is `μ`-almost
surely finite without requiring class `(D)` (Neveu Proposition VI-1-3). -/
theorem epsOptimalStoppingTime_ae_lt_top [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hbdd : BddAbove (Set.range fun τ : BoundedStoppingTimeFrom 𝓕 0 ↦ ∫ ω, stoppedValue Y τ.1 ω ∂μ))
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᵐ ω ∂μ, epsOptimalStoppingTime μ 𝓕 Y ε n ω < ⊤ := by
  sorry

/-- **Inheritance of `TauCeti.IsClassD` by `snellEnvelopeInf`** (Neveu Proposition VI-1-4). -/
theorem IsClassD.snellEnvelopeInf [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) :
    TauCeti.IsClassD (TauCetiRoadmap.EssentialSupremumAndL0Lattice.snellEnvelopeInf μ 𝓕 Y) 𝓕 μ := by
  sorry

/-- **`ε`-optimality of `epsOptimalStoppingTime` under `TauCeti.IsClassD`** (`ε > 0`, Neveu
Proposition VI-1-4; class `(D)` is essential, as the doubling-martingale counterexample shows). -/
theorem sub_eps_le_condExp_stoppedValue_epsOptimalStoppingTime [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Integrable (stoppedValue Y (epsOptimalStoppingTime μ 𝓕 Y ε n)) μ ∧
      snellEnvelopeInf μ 𝓕 Y n - (fun _ ↦ ε) ≤ᵐ[μ]
        μ[stoppedValue Y (epsOptimalStoppingTime μ 𝓕 Y ε n) | 𝓕 n] := by
  sorry

end Properties

end Layer5_2

/-! ### §5.3 Infinite-horizon optimal stopping theorems (Neveu class `(D)` & Ferguson regime) -/

section Layer5_3

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Almost-sure and `L¹` limit `Z_∞` of `snellEnvelopeInf μ 𝓕 Y`** as `n → ∞`, defined via
`MeasureTheory.Filtration.limitProcess` applied to the submartingale `-snellEnvelopeInf μ 𝓕 Y`. -/
def snellLimit (μ : Measure Ω) (𝓕 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) : Ω → ℝ :=
  -𝓕.limitProcess (-snellEnvelopeInf μ 𝓕 Y) μ

/-- **Extended stopped value `stoppedValueWithTop u u_top τ`** on `WithTop ℕ`, evaluating `u k ω`
when `τ ω = (k : ℕ)` and the terminal payoff `u_top ω` when `τ ω = ⊤` (Neveu §VI-2). -/
def stoppedValueWithTop {β : Type*} (u : ℕ → Ω → β) (u_top : Ω → β)
    (τ : Ω → WithTop ℕ) (ω : Ω) : β :=
  (τ ω).recTopCoe (u_top ω) (fun k ↦ u k ω)

/-- **Canonical `limsup`-extended stopped value `extendedStoppedValue Y τ`**, specializing
`stoppedValueWithTop` to the terminal payoff `(Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop).toReal`
on `{τ = ⊤}`. -/
def extendedStoppedValue (Y : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) : Ω → ℝ :=
  stoppedValueWithTop Y (fun ω ↦ (Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop).toReal) τ

section Properties

variable {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}

/-- Under `TauCeti.IsClassD Y 𝓕 μ` on a finite measure space, `snellEnvelopeInf μ 𝓕 Y k` converges
both `μ`-almost surely and in `L¹(μ)` to `snellLimit μ 𝓕 Y`, which is `⨆ k, 𝓕 k`-measurable and
`μ`-integrable. -/
theorem tendsto_snellEnvelopeInf_snellLimit [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ) :
    Integrable (snellLimit μ 𝓕 Y) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ snellEnvelopeInf μ 𝓕 Y k ω) atTop
        (𝓝 (snellLimit μ 𝓕 Y ω))) ∧
      Tendsto (fun k ↦ eLpNorm (snellEnvelopeInf μ 𝓕 Y k - snellLimit μ 𝓕 Y) 1 μ)
        atTop (𝓝 0) := by
  sorry

/-- As `ε ↓ 0`, `epsOptimalStoppingTime μ 𝓕 Y ε n` increases pointwise to
`optimalStoppingTimeInf μ 𝓕 Y n` along any positive sequence tending to `0`. -/
theorem tendsto_epsOptimalStoppingTime_optimalStoppingTimeInf {ε : ℕ → ℝ}
    (hanti : Antitone ε) (hpos : ∀ m, 0 < ε m) (htend : Tendsto ε atTop (𝓝 0))
    (n : ℕ) (ω : Ω) :
    Tendsto (fun m ↦ epsOptimalStoppingTime μ 𝓕 Y (ε m) n ω) atTop
      (𝓝 (optimalStoppingTimeInf μ 𝓕 Y n ω)) := by
  sorry

/-- **Neveu's extended infinite-horizon optimal stopping theorem under class `(D)` and upper
semicontinuity at `∞` (Neveu Theorem VI-2-1).** Let `Y` be of class `(D)` and let `Y_top : Ω → ℝ` be
an integrable `⨆ k, 𝓕 k`-strongly measurable terminal payoff at `⊤` satisfying
`limsup_{k → ∞} (Y k ω : EReal) ≤ (Y_top ω : EReal)` `μ`-a.e. and `Y_top ≤ᵐ[μ] snellLimit μ 𝓕 Y`.
Then `optimalStoppingTimeInf μ 𝓕 Y n` (valued in `WithTop ℕ`) attains `snellEnvelopeInf μ 𝓕 Y n`. -/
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

/-- **Global optimality over all `WithTop ℕ`-valued stopping times under class `(D)` and upper
semicontinuity at `∞` (Neveu Theorem VI-2-1).** -/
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

/-- **Canonical `L¹`-dominated specialization via `extendedStoppedValue`.** Under an integrable
envelope `|Y k| ≤ᵐ[μ] G`, `snellLimit μ 𝓕 Y` equals `(limsup Y_m).toReal` `μ`-a.e., and
`optimalStoppingTimeInf μ 𝓕 Y n` attains `snellEnvelopeInf μ 𝓕 Y n` for `extendedStoppedValue Y`
over all `WithTop ℕ`-valued stopping times `τ ≥ n`. -/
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

/-- **Martingale/hitting characterization of optimal a.s.-finite stopping times under class `(D)`
(Neveu Proposition VI-2-6).** An a.s.-finite stopping time `τ` attains `∫ snellEnvelopeInf μ 𝓕 Y 0`
if and only if `stoppedValue Y τ =ᵐ[μ] stoppedValue (snellEnvelopeInf μ 𝓕 Y) τ` and the stopped
Snell envelope `stoppedProcess (snellEnvelopeInf μ 𝓕 Y) τ` is a martingale. -/
theorem isOptimal_afiniteStoppingTime_iff [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hD : TauCeti.IsClassD Y 𝓕 μ)
    (τ : AFiniteStoppingTimeFrom 𝓕 μ 0) :
    ∫ ω, stoppedValue Y τ.1 ω ∂μ = ∫ ω, snellEnvelopeInf μ 𝓕 Y 0 ω ∂μ ↔
      stoppedValue Y τ.1 =ᵐ[μ] stoppedValue (snellEnvelopeInf μ 𝓕 Y) τ.1 ∧
        Martingale (stoppedProcess (snellEnvelopeInf μ 𝓕 Y) τ.1) 𝓕 μ := by
  sorry

/-- **Existence and minimality of a.s.-finite optimal stopping times under class `(D)` (Neveu
Proposition VI-2-3).** Under `TauCeti.IsClassD Y 𝓕 μ`, an a.s.-finite optimal stopping time from
`n` exists if and only if `optimalStoppingTimeInf μ 𝓕 Y n < ⊤` `μ`-a.s., in which case
`optimalStoppingTimeInf μ 𝓕 Y n` itself attains `snellEnvelopeInf μ 𝓕 Y n` and is the **least**
optimal stopping time (`optimalStoppingTimeInf μ 𝓕 Y n ≤ᵐ[μ] σ.1`). -/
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

/-- **Ferguson's supermartingale and Bellman theorem under an integrable upper majorant** (Ferguson
*Optimal Stopping and Applications* §3.2 Theorem 2, Assumption A1: `∃ W ∈ L¹, ∀ k, Y k ≤ᵐ[μ] W`).
Here `snellEnvelopeFin` is the Snell envelope over all integrable `μ`-a.s.-finite stopping times. -/
theorem supermartingale_and_bellman_snellEnvelopeFin_of_upperBound [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hup : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, Y k ≤ᵐ[μ] W) :
    Supermartingale (snellEnvelopeFin μ 𝓕 Y) 𝓕 μ ∧
      (∀ n, Y n ≤ᵐ[μ] snellEnvelopeFin μ 𝓕 Y n) ∧
      ∀ n, snellEnvelopeFin μ 𝓕 Y n =ᵐ[μ] Y n ⊔ μ[snellEnvelopeFin μ 𝓕 Y (n + 1) | 𝓕 n] := by
  sorry

/-- **Ferguson's finite-time optimal stopping theorem under an integrable upper majorant and decay
at `∞`** (Ferguson *Optimal Stopping and Applications* §3.2 Theorem 3, Assumptions A1 + A2:
`Y k ≤ᵐ[μ] W ∈ L¹` and `Y k → -∞` `μ`-a.s., where `Y` fails class `(D)` so `snellEnvelopeFin`
rather than `snellEnvelopeInf` is the true value process). Then `optimalStoppingTimeFin μ 𝓕 Y n` is
`μ`-almost surely finite, has `μ`-integrable stopped reward, and attains `snellEnvelopeFin μ 𝓕 Y n`. -/
theorem optimalStoppingTimeFin_optimal_of_upperBound_tendsto_atBot [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hup : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, Y k ≤ᵐ[μ] W)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Y k ω) atTop atBot) (n : ℕ) :
    (∀ᵐ ω ∂μ, optimalStoppingTimeFin μ 𝓕 Y n ω < ⊤) ∧
      Integrable (stoppedValue Y (optimalStoppingTimeFin μ 𝓕 Y n)) μ ∧
      μ[stoppedValue Y (optimalStoppingTimeFin μ 𝓕 Y n) | 𝓕 n] =ᵐ[μ]
        snellEnvelopeFin μ 𝓕 Y n := by
  sorry

/-- **Global value of the infinite-horizon optimal stopping problem in Ferguson's `A1 + A2`
regime.** -/
theorem isGreatest_integral_stoppedValue_of_upperBound_tendsto_atBot [IsFiniteMeasure μ]
    (hY : StronglyAdapted 𝓕 Y) (hint : ∀ k, Integrable (Y k) μ)
    (hup : ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ k, Y k ≤ᵐ[μ] W)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Y k ω) atTop atBot) :
    IsGreatest
      {x : ℝ | ∃ τ : IntegrableStoppingTimeFrom 𝓕 μ Y 0,
        ∫ ω, stoppedValue Y τ.1 ω ∂μ = x}
      (∫ ω, snellEnvelopeFin μ 𝓕 Y 0 ω ∂μ) := by
  sorry

end Properties

end Layer5_3

end TauCetiRoadmap.EssentialSupremumAndL0Lattice

end

end
