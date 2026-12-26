# Roadmap: continuous-time Hᵖ, BMO and Burkholder–Davis–Gundy inequalities

**Summary.** For a continuous-time càdlàg local martingale with jumps, the pathwise supremum and the square root of the quadratic variation control one another in Lᵖ for every finite exponent 1 ≤ p < ∞. This roadmap develops the Dellacherie–Meyer theory of optional dual projections, potential-energy inequalities, Burkholder–Davis–Gundy inequalities with jumps, the martingale Banach spaces Hᵖ and BMO, and the semimartingale Banach spaces ℋᵖ on the nonnegative half-line under the usual conditions.

Headline theorems:

- *Optional dual projections, Meyer energy, and Garsia–Neveu.* Every raw right-continuous nondecreasing process vanishing at zero that is locally integrable admits a unique adapted optional dual projection whose Doléans measure agrees with that of the raw process on all optional sets, which satisfies adjoint duality against optional projections, and whose predictable compensator agrees with the predictable dual projection. For an adapted increasing process A generating a potential Z, the second moment satisfies Meyer's energy identity E[A_∞²] = 2 E[∫ Z dA] + E[∑ (ΔA)²], and if the conditional remaining increase from every stopping-time left limit is bounded by C, then the nth conditional moment is bounded by n! Cⁿ, the real pth moment for 1 ≤ p < ∞ is bounded by Γ(p + 1) Cᵖ, and the exponential moment at rate r below 1/C is bounded by (1 − r C)⁻¹. Conditional domination by a nonnegative random variable X yields the Garsia–Neveu bound with factor p in Lᵖ for all 1 ≤ p < ∞.
- *Compensator inequalities, Davis decomposition, and Burkholder–Davis–Gundy inequalities with jumps.* Comparing an adapted increasing process with its predictable compensator gives factor p in Lᵖ for 1 ≤ p < ∞, factor 2 − r in Lʳ for 0 < r ≤ 1, and jump-corrected reverse bounds in both regimes. Every adapted càdlàg local martingale vanishing at zero splits as a locally square-integrable martingale with predictably bounded jumps plus a local martingale of locally integrable variation controlled in every Lᵖ norm (1 ≤ p < ∞) by the maximal jump. Consequently, for every 1 ≤ p < ∞, the Lᵖ norms of the terminal supremum and the square root of the total quadratic variation are equivalent up to constants depending only on p for every adapted càdlàg local martingale, and predictable-bracket bounds hold on 1 ≤ p ≤ 2 and 2 ≤ p < ∞.
- *Martingale spaces Hᵖ, BMO, John–Nirenberg, reverse Hölder weights, and Fefferman duality.* The continuous-time martingale spaces Hᵖ (1 ≤ p < ∞) and BMO are Banach spaces, with H² isometric to the Hilbert space ℳ² of square-integrable martingales and bounded martingales dense in every Hᵖ. Martingales in BMO have jumps bounded simultaneously by their BMO₁ norm, are characterized by exponential John–Nirenberg integrability of maximal oscillations and quadratic variations, have equivalent BMO_p norms for all 1 ≤ p < ∞, and yield (for ΔM ≥ −1 + δ) strictly positive uniformly integrable stochastic exponentials satisfying reverse Hölder (R_p) and Muckenhoupt (A_q) inequalities, with converses under jump-ratio bounds and Gehring self-improvement. Fefferman's unweighted and weighted inequalities hold with constant √2, and the Fefferman bracket pairing yields a topological linear isomorphism (H¹)* ≃ BMO.
- *Semimartingale spaces, Émery's inequalities, and Yor–Émery duality.* For 1 ≤ p ≤ ∞, the semimartingale spaces ℋᵖ normed by the infimum over decompositions are Banach spaces of special semimartingales, and for 1 ≤ p < ∞ the canonical predictable decomposition achieves the norm up to factor 2p + 1. Predictable stochastic integration satisfies Émery's bounded, Hölder, and BMO multiplier inequalities. An adapted càdlàg process vanishing at zero is a semimartingale if and only if it belongs prelocally to ℋ^∞, and is a special semimartingale if and only if it belongs locally to ℋ¹. On ℋ¹, membership and norm are characterized both by the Yor–Émery supremum over bounded predictable integrands and by uniform L¹ boundedness on elementary integrals of simple processes; the martingale part is a complemented summand, Fefferman's bracket bound extends with constant √2, and BMO martingales paired with bounded predictable processes norm the space.

This roadmap builds on [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) (projections, section theorems, compensators, and local-martingale jump decompositions) and [SemimartingaleIntegration](../SemimartingaleIntegration/README.md) (square-integrable martingales, quadratic variations, semimartingales, stochastic integration, Bichteler–Dellacherie, and Itô's formula), using Mathlib and Tau Ceti for filtrations, conditional expectations, Lᵖ duality, class D, and Khintchine inequalities. It complements [StochasticCalculus](../StochasticCalculus/README.md) (continuous-path BDG and stochastic exponentials) and [BanachValuedMartingales](../BanachValuedMartingales/README.md) (discrete Banach-valued martingales), and feeds [StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md), weighted martingale inequalities, and semimartingale change of measure.

Layer 1 builds optional dual projections, potentials, Meyer energy bounds, Garsia–Neveu, and bounded-potential John–Nirenberg. Layer 2 derives compensator inequalities, the Davis decomposition, and jump BDG and predictable-bracket inequalities. Layer 3 constructs Hᵖ and BMO, John–Nirenberg, stochastic-exponential reverse Hölder and Muckenhoupt links, and Fefferman duality. Layer 4 constructs ℋᵖ, Émery's inequalities, prelocal/local characterizations, and Yor–Émery and ℋ¹–BMO duality.

## Conventions

- **Time index, probability space, and filtration.** Time is `ℝ≥0`, an index of the conventions of GeneralTheoryOfProcesses and SemimartingaleIntegration. The space `(Ω, mΩ)` carries a probability measure `P` (`[IsProbabilityMeasure P]`), and `𝓕 : Filtration ℝ≥0 mΩ` satisfies the usual conditions `[𝓕.IsRightContinuous] [𝓕.IsComplete P]`. Random times take values in `WithTop ℝ≥0`, with `⊤` denoting `+∞`.
- **Real-valued càdlàg processes and indistinguishability.** Processes are real-valued `X : ℝ≥0 → Ω → ℝ`. Path regularity (`IsCadlag`, `IsRightContinuous`, `Monotone`, `HasFiniteVariation`) is stated for every `ω`, and process identities hold up to indistinguishability (`X ≡ᵐ[P] Y`, Mathlib `ProbabilityTheory.Indistinguishable`). Quotients modulo indistinguishability live inside `AEEqProcess Ω ℝ 𝓕 P` (`Ω →ₚ[P, 𝓕] ℝ`, SemimartingaleIntegration §2.1).
- **Initial values at `t = 0` and Dellacherie–Meyer's `X_{0-} = 0` convention.** In GeneralTheoryOfProcesses and SemimartingaleIntegration, `stieltjesMeasureOfMono`, `doleansMeasureOfMono`, `variationProcess`, `compensator`, `semimartQuadVariation`, `semimartCovariation`, `predQuadVariation`, and `semimartIntegral` integrate over `(0, t]` and vanish at `t = 0`. To match Dellacherie–Meyer's norms on nonzero initial values (including `H² = ℳ²` isometrically):
  - Optional dual projections (`IsOptionalDualProjection`, `optionalDualProjection`) vanish at `0`, matching `doleansMeasureOfMono P A` and `compensator`. Any nonzero `A 0 ∈ L¹` projects separately to `E[A 0 | 𝓕 0]`.
  - Total quadratic variation is `totalQuadVariation X 𝓕 P t ω = X 0 ω ^ 2 + semimartQuadVariation X 𝓕 P t ω`, with terminal extended value `quadVariationInf X 𝓕 P ω = ⨆ t, ENNReal.ofReal (totalQuadVariation X 𝓕 P t ω)`.
  - Total covariation variation is `covariationVarInf M N 𝓕 P ω = ‖M 0 ω * N 0 ω‖ₑ + eVariationOn (semimartCovariation M N 𝓕 P · ω) Set.univ`, and the bracket pairing is `feffermanPairing M N 𝓕 P = ∫ ω, (M 0 ω * N 0 ω + 𝓕.limitProcess (semimartCovariation M N 𝓕 P) P ω) ∂P`.
  - For `BMO`, `leftValueAtZero M τ 𝓕 P` equals `0` on `{τ = 0}`, `leftLimProcess M t` on `{τ = t > 0}`, and `𝓕.limitProcess M P` on `{τ = ⊤}`; for positive martingales in `(R_p)`, `stoppedLeftLim' Z τ 𝓕 P` agrees with it except on `{τ = 0}`, where it equals `Z_0`.
  - For a semimartingale decomposition `X = X_0 + M + A` (`IsSemimartingaleDecomposition X M A 𝓕 P`, `M 0 = A 0 = 0`), `X 0` enters `semimartHpDecompCost` as `(X 0 ^ 2 + [M]_∞)^{1/2}`, matching `Hᵖ` when `A = 0`.
- **Extended-real conditional expectations and norms.** Conditional inequalities for nonnegative quantities use Mathlib's `MeasureTheory.condLExp` without integrability hypotheses, and extended `Lᵖ` seminorms apply `MeasureTheory.eLpNorm` to `ℝ≥0∞`-valued functions (never `.toReal` inside `eLpNorm`). Exponents for `Hᵖ`, `BMO_p`, and BDG are real `p : ℝ` with `1 ≤ p`; exponents for `ℋᵖ` are `p : ℝ≥0∞` with `1 ≤ p` (`1 ≤ p ≤ ∞`).
- **Suggested signatures.** [Suggested.lean](Suggested.lean) gives suggested Lean signatures in the same section order; `README.md` stays definitive.

## Layer 1: Optional dual projections, potentials, energy inequalities, and Garsia–Neveu

### 1.1 Raw increasing processes and optional dual projections

For a raw (not necessarily adapted) increasing process `A`, the **optional dual projection** `Aᵒ` complements the predictable dual projection `compensator` (`Aᵖ`, GeneralTheoryOfProcesses §4.6) on `𝓕.optional` (Dellacherie–Meyer VI.73–75).

**Definitions.**

- `HasRawIntegrableMono A P`: raw process `A : ℝ≥0 → Ω → ℝ` with `∀ t, Measurable (A t)`, every path monotone and right-continuous, `A 0 = 0`, and `∫⁻ ω, ⨆ t, ENNReal.ofReal (A t ω) ∂P < ∞`.
- `HasRawLocallyIntegrableMono A 𝓕 P`: pointwise measurability, monotonicity, right-continuity, and `A 0 = 0`, together with `Locally (HasRawIntegrableMono · P) 𝓕 A P`.
- `IsOptionalDualProjection A Ao 𝓕 P`: `Ao` is strongly adapted, monotone, right-continuous, vanishes at `0`, satisfies `HasLocallyIntegrableVariation Ao 𝓕 P`, and `doleansMeasureOfMono P A S = doleansMeasureOfMono P Ao S` for every `S ∈ 𝓕.optional`.
- `optionalDualProjection A 𝓕 P` (`Aᵒ`): chosen `Ao` satisfying `IsOptionalDualProjection A Ao 𝓕 P`, or `0` if none exists.

**Targets.**

1. **Existence and uniqueness** (`HasRawLocallyIntegrableMono.exists_isOptionalDualProjection`, `IsOptionalDualProjection.indistinguishable`): every `A` satisfying `HasRawLocallyIntegrableMono A 𝓕 P` has an optional dual projection `optionalDualProjection A 𝓕 P`, unique up to indistinguishability (Dellacherie–Meyer VI.73).
2. **Doléans integral and adjoint duality** (`IsOptionalDualProjection.lintegral_eq`, `IsOptionalDualProjection.integral_stieltjesIntegral_optionalProjection`): for `HasRawLocallyIntegrableMono A 𝓕 P` and `IsOptionalDualProjection A Ao 𝓕 P`, `E[∫ H dA] = E[∫ H dAo]` for every nonnegative `𝓕.optional`-measurable `H`; when `HasRawIntegrableMono A P`, every bounded jointly measurable `X` with optional projection `Y` (`IsOptionalProjection 𝓕 P X Y`) satisfies `E[∫_{(0, t]} Y dA] = E[∫_{(0, t]} X dAo]` for all `t : ℝ≥0` (Dellacherie–Meyer VI.73).
3. **Adapted invariance and stopping-time jumps** (`IsOptionalDualProjection.of_stronglyAdapted`, `IsOptionalDualProjection.jumpAt_ae_eq_condExp`): an adapted increasing process vanishing at `0` with locally integrable variation is its own optional dual projection; for `HasRawIntegrableMono A P` and any stopping time `τ`, `jumpAt Ao τ =ᵐ[P] P[jumpAt A τ | hτ.measurableSpace]` (Dellacherie–Meyer VI.75).
4. **Compatibility with `Aᵖ` and signed extension** (`IsOptionalDualProjection.doleansMeasure_compensator_eq`, `exists_signed_optionalDualProjection`): `doleansMeasureOfMono P A` agrees on `𝓕.predictable` with `doleansMeasureOfMono P (compensator Ao 𝓕 P)` (`(Aᵒ)ᵖ = Aᵖ`, Dellacherie–Meyer VI.74–75); Jordan decomposition via `posVariationProcess` and `negVariationProcess` yields an adapted finite-variation optional dual projection for signed raw processes.

**Route.** First assume `HasRawIntegrableMono A P` (Dellacherie–Meyer VI.73). Exhaust the atomic mass of `doleansMeasureOfMono P A` on pairwise disjoint stopping-time graphs `[[τ_n]]` to define the adapted pure-jump part `Aᵒ_d = ∑_n E[ΔA_{τ_n} | 𝓕_{τ_n}] 1_{[[τ_n, ∞[[}`. The remainder `A_1 = A - ∑_n ΔA_{τ_n} 1_{[[τ_n, ∞[[}` puts zero Doléans mass on every stopping-time graph `[[σ]]`, so the Doob–Meyer predictable part `B_1` of the class D submartingale `ᵒ(A_1)` (GeneralTheoryOfProcesses §3.4, §4.4) is continuous and agrees in Doléans measure with `A_1` on `𝓕.optional` (since every optional set differs from a predictable set by a thin set); setting `Aᵒ = B_1 + Aᵒ_d` gives `IsOptionalDualProjection A Aᵒ 𝓕 P`. Localization along `τ_n ↑ ∞` and gluing (GeneralTheoryOfProcesses §2.5) yield Target 1. For uniqueness, localize along a common sequence `τ_n ↑ ∞` making `Ao^{τ_n}` and `Ao'^{τ_n}` integrable: testing `]]σ_F, ∞[[ ∈ 𝓕.optional` (`F ∈ 𝓕_σ`) shows `N := Ao^{τ_n} - Ao'^{τ_n}` is a martingale (`E[N_∞ - N_σ | 𝓕_σ] = 0`), testing `[[σ_F]] ∈ 𝓕.optional` with the optional section theorem (GeneralTheoryOfProcesses §1.8) on `{ΔN ≠ 0}` shows `N` is continuous a.s., and a continuous finite-variation martingale vanishing at `0` is predictable and hence `0` a.s. (GeneralTheoryOfProcesses §4.6). Adjoint duality combines `E[∫ Y dA] = E[∫ Y dAo]` (`Y` optional) with `E[∫ Y dAo] = E[∫ X dAo]` (`Ao` adapted and `Y = ᵒX`, GeneralTheoryOfProcesses §4.4). Target 3 tests `H = 1_{[[τ]]} 1_F` (`F ∈ 𝓕_τ`); Target 4 uses `𝓕.predictable ≤ 𝓕.optional` (`Filtration.predictable_le_optional`) and GeneralTheoryOfProcesses §4.6.

*Needs:* GeneralTheoryOfProcesses §0.3, §1.1, §1.4, §1.8, §2.4, §2.5, §3.3, §3.4, §4.1, §4.2, §4.4, §4.6; Mathlib `MeasureTheory.condExp`, `MeasureTheory.Measure.trim`, `MeasureTheory.lintegral`; Tau Ceti `TauCeti.Probability.Process.Filtration.Optional`.

**Checks.**

- If `ξ ≥ 0` is `𝓕_1`-measurable and independent of `𝓕_t` for `t < 1`, then `A_t = ξ 1_{[1, ∞)}(t)` is adapted, so `Aᵒ = A`, whereas `Aᵖ_t = E[ξ] 1_{[1, ∞)}(t)` differs whenever `ξ` is non-constant.
- If `η ≥ 0` is measurable only at `t = 2` (`𝓕_t` trivial for `t < 2`), then `A_t = η 1_{[1, ∞)}(t)` is raw and `Aᵒ_t = E[η] 1_{[1, ∞)}(t)`, with `ΔAᵒ_1 = E[η | 𝓕_1]`.
- Non-example: a raw constant `A_t = ξ` (`ξ` not `𝓕_0`-measurable) has `doleansMeasureOfMono P A = 0` because Stieltjes measures do not charge `{0}`; requiring `A 0 = 0` separates `(0, ∞)` variation from `E[A 0 | 𝓕 0]`.

### 1.2 Potentials generated by increasing processes and Meyer's energy identities

An adapted right-continuous increasing process `A` with `A 0 = 0` and integrable terminal limit `A_∞` generates the càdlàg potential `Z_t = E[A_∞ - A_t | 𝓕_t]` (Dellacherie–Meyer VI.89–100, VI.105).

**Definitions.**

- `increasingLimit A ω`: terminal limit `A_∞ = ⨆ t : ℝ≥0, ENNReal.ofReal (A t ω)` in `ℝ≥0∞`.
- `stoppedIncreasingValue A τ ω`: stopped value `A_τ = ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω), ENNReal.ofReal (A t ω)`, equal to `A_∞` on `{τ = ⊤}`.
- `potentialOfIncreasing A 𝓕 P`: `t ↦ cadlagModifReal (fun s ↦ P[fun ω' ↦ (increasingLimit A ω').toReal | 𝓕 s]) t - A t`.
- `IsBMOPotential A C 𝓕 P`: `A` is strongly adapted, monotone, right-continuous, `A 0 = 0`, and `condLExp hτ.measurableSpace P (fun ω ↦ increasingLimit A ω - leftValue A τ ω) ≤ᵐ[P] fun _ ↦ C` for every stopping time `τ`.

**Targets.**

1. **Class D potential** (`potentialOfIncreasing_supermartingale_and_isClassD`): for adapted monotone right-continuous `A` with `A 0 = 0` and `E[A_∞] < ∞`, `potentialOfIncreasing A 𝓕 P` is a nonnegative càdlàg supermartingale of class D vanishing a.s. at `∞` (Dellacherie–Meyer VI.89–92).
2. **Pathwise Stieltjes identities** (`sq_increasingLimit_eq_stieltjes`, `rpow_increasingLimit_le_stieltjes`): for monotone right-continuous `f : ℝ≥0 → ℝ` with `f 0 = 0`, `f_∞² = 2 ∫_{(0, ∞)} (f_∞ - f_s) df_s + ∑_{s > 0} (Δf_s)²` (for `f_∞ < ∞`) and `f_∞ᵖ ≤ p ∫_{(0, ∞)} (f_∞ - f_{s-}) d(f_s^{p-1})` for all `p > 1`.
3. **Meyer's quadratic energy identities** (`meyer_energy_identity`, `meyer_energy_identity_predictable`): for adapted increasing `A` (`A 0 = 0`, `E[A_∞] < ∞`), `E[A_∞²] = 2 E[∫_{(0, ∞)} Z_s dA_s] + E[∑_{s > 0} (ΔA_s)²]`; when `A` is predictable, `E[A_∞²] = E[∫_{(0, ∞)} (Z_s + Z_{s-}) dA_s]` (Dellacherie–Meyer VI.99).
4. **Meyer's factorial energy inequalities** (`meyer_energy_factorial_adapted`, `meyer_energy_factorial_predictable`): under `IsBMOPotential A C 𝓕 P`, `E[(A_∞ - A_{τ-})ⁿ | 𝓕_τ] ≤ n! Cⁿ` for all stopping times `τ` and `E[A_∞ⁿ] ≤ n! Cⁿ`; for predictable `A` with `E[A_∞] < ∞` and `Z_t ≤ C` a.s. (`0 ≤ C`), `E[A_∞ⁿ] ≤ n! Cⁿ` (Dellacherie–Meyer VI.99, VI.105).
5. **Meyer's real-exponent energy inequalities** (`meyer_energy_rpow_adapted`, `meyer_energy_rpow_predictable`): for every real `1 ≤ p < ∞` and `0 ≤ C`, `E[A_∞ᵖ] ≤ Γ(p + 1) Cᵖ` holds both under `IsBMOPotential A (ENNReal.ofReal C) 𝓕 P` and for predictable `A` with `E[A_∞] < ∞` and `Z_t ≤ C` a.s. (Dellacherie–Meyer VI.99–100, VI.105).

**Route.** Target 1 uses `cadlagModifReal` (GeneralTheoryOfProcesses §§2.3–2.4, §2.7) and `0 ≤ Z_t ≤ E[A_∞ | 𝓕_t]`. Target 2 applies Tonelli on `(0, ∞)²` splitting off the diagonal `{(s, s)}` for `p = 2`, and applies convexity `f(s)ᵖ - f(s-)ᵖ ≤ p f(s)^{p-1} Δf(s)` plus Tonelli on `h(s) = f(s)^{p-1}` (`h(0) = 0`) for `p > 1`. Targets 3–4 replace `A_∞ - A_s` by its optional projection `Z_s` (§1.1) and `A_∞ - A_{s-}` by its predictable projection `Z_{s-}` (GeneralTheoryOfProcesses §4.4), then run induction on `n` via `(A_∞ - A_{τ-})ⁿ ≤ n ∫_{[τ, ∞)} (A_∞ - A_{s-})^{n-1} dA_s`. Target 5: for `C = 0`, `A_∞ = 0` a.s.; for `C > 0` and `u > 0`, let `T_u = inf{t : A_t ≥ u}` (a stopping time when `A` is adapted, and a predictable time when `A` is predictable since `[[T_u, ∞[[ = {A ≥ u}` is predictable, GeneralTheoryOfProcesses §1.5). Since `A_{T_u -} ≤ u` on `{T_u < ∞}` and `{A_∞ > u} ⊆ {T_u < ∞} ⊆ {A_∞ ≥ u}`, `g(u) := E[(A_∞ - u)⁺] ≤ E[1_{T_u < ∞} (A_∞ - A_{T_u -})] ≤ C P(A_∞ ≥ u) = -C g'(u)` for a.e. `u > 0`, with `g(0) = E[A_∞] ≤ C`. Hence `g(u) ≤ C e^{-u/C}`, and integrating `p(p - 1) u^{p-2} g(u) du` for `p > 1` yields `E[A_∞ᵖ] ≤ Γ(p + 1) Cᵖ`.

*Needs:* §1.1; GeneralTheoryOfProcesses §0.2, §0.3, §1.2, §1.5, §2.3, §2.4, §2.7, §4.4; SemimartingaleIntegration §4.1; Mathlib `MeasureTheory.condLExp`, `MeasureTheory.lintegral_prod`, `MeasureTheory.Supermartingale`, `Real.Gamma`, `Nat.factorial`; Tau Ceti `TauCeti.Probability.Martingale.ClassD`.

**Checks.**

- For `T₁ ~ Exp(1/C)` (`C > 0`) and continuous predictable `A_t = t ∧ T₁`, `Z_t = C 1_{t < T₁} ≤ C` and `E[A_∞ᵖ] = Γ(p + 1) Cᵖ` achieves exact equality in Targets 4 and 5 for every `p ≥ 1`.
- Non-example for dropping `A_{τ-}` on adapted `A`: take `T ~ Exp(1)` and independent `ξ ≥ 0` revealed at `T` with `E[ξ] = 1, E[ξ²] = ∞`, `A_t = ξ 1_{[T, ∞)}(t)`. Then `Z_t = 1_{t < T} ≤ 1` and `ΔA_t = 0` a.s. at every deterministic `t`, yet `E[A_∞²] = ∞`, confirming both stopping-time quantification in `IsBMOPotential` and predictability in the predictable forms.
- Exponents `0 < p < 1` fail `Γ(p + 1) Cᵖ`: deterministic `A_t = C 1_{[1, ∞)}(t)` has `E[A_∞^{1/2}] = C^{1/2} > (√π / 2) C^{1/2} = Γ(3/2) C^{1/2}`.

### 1.3 Garsia–Neveu inequality and continuous-time John–Nirenberg for bounded potentials

**Definitions.**

- `ennrealExp x`: extended exponential on `ℝ≥0∞`, mapping `⊤` to `⊤` and finite `x` to `ENNReal.ofReal (Real.exp x.toReal)` (so `ennrealExp (0 * ⊤) = 1` and `ennrealExp (r * ⊤) = ⊤` for `r > 0`).

**Targets.**

1. **Garsia–Neveu inequality, adapted form** (`garsiaNeveu_adapted`): for real `p ≥ 1`, adapted monotone right-continuous `A` with `A 0 = 0`, and nonnegative measurable `X : Ω → ℝ≥0∞` satisfying `E[A_∞ - A_{τ-} | 𝓕_τ] ≤ E[X | 𝓕_τ]` a.s. for every stopping time `τ`, `∫⁻ ω, (increasingLimit A ω) ^ p ∂P ≤ ENNReal.ofReal (p ^ p) * ∫⁻ ω, (X ω) ^ p ∂P` (Dellacherie–Meyer VI.101–103).
2. **Garsia–Neveu inequality, predictable form** (`garsiaNeveu_predictable`): for predictable `A` satisfying `E[A_∞ - A_τ | 𝓕_τ] ≤ E[X | 𝓕_τ]` a.s. for every stopping time `τ` (via `stoppedIncreasingValue`), the same bound `E[A_∞ᵖ] ≤ pᵖ E[Xᵖ]` holds for all `p ≥ 1`.
3. **John–Nirenberg exponential and tail inequalities, adapted form** (`johnNirenberg_potential_adapted`, `johnNirenberg_potential_tail`): under `IsBMOPotential A (ENNReal.ofReal c) 𝓕 P` (`0 ≤ c`), for `0 ≤ r` with `r c < 1` and every stopping time `τ`, `E[exp(r (A_∞ - A_{τ-})) | 𝓕_τ] ≤ (1 - r c)⁻¹` a.s.; for `0 < c` and `t ≥ 0`, `P(A_∞ - A_{τ-} ≥ t | 𝓕_τ) ≤ 2 exp(-t / (2 c))` a.s. (Dellacherie–Meyer VI.105–113).
4. **John–Nirenberg exponential inequality, predictable form** (`johnNirenberg_potential_predictable`): for predictable increasing `A` with `A 0 = 0`, `E[A_∞] < ∞`, and `potentialOfIncreasing A 𝓕 P t ≤ c` a.s. (`0 ≤ c`), `E[exp(r A_∞)] ≤ (1 - r c)⁻¹` for every `0 ≤ r` with `r c < 1`.

**Route.** Target 1: `p = 1` evaluates the domination hypothesis at `τ = 0`. For `p > 1`, truncate `A` to `A^(K) = min A K` (`K > 0`), which preserves adaptedness, monotonicity, right-continuity, `A^(K)_0 = 0`, and the domination hypothesis (since `min · K` is `1`-Lipschitz nondecreasing) while ensuring `E[(A^(K)_∞)ᵖ] ≤ Kᵖ < ∞`. Apply `rpow_increasingLimit_le_stieltjes` (§1.2) to `A^(K)`, replace `A^(K)_∞ - A^(K)_{s-}` by its optional projection `≤ E[X | 𝓕_s]`, apply Hölder `(p, p / (p - 1))`, divide by `E[(A^(K)_∞)ᵖ]^{1 - 1/p}`, and let `K → ∞` by monotone convergence. Target 2 runs the same argument via predictable projections (announcing each predictable time `τ` by `τ_n ↑ τ` gives `E[A_∞ - A_{τ-} | 𝓕_{τ-}] ≤ E[X | 𝓕_{τ-}]`). Targets 3 and 4 sum the Taylor series `∑ (rⁿ / n!) E[(A_∞ - A_{τ-})ⁿ | 𝓕_τ] ≤ (1 - r c)⁻¹` from §1.2 Target 4 via conditional monotone convergence, and apply conditional Markov at `r = (2 c)⁻¹` for the tail bound.

*Needs:* §1.1, §1.2; GeneralTheoryOfProcesses §1.5, §1.9, §4.4; SemimartingaleIntegration §4.1; Mathlib `MeasureTheory.condLExp`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Real.exp_eq_exp_ℝ`, `tsum_geometric_of_lt_one`.

**Checks.**

- For `A_t = t ∧ T₁` with `T₁ ~ Exp(1/C)`, `E[exp(r A_∞)] = (1 - r C)⁻¹` for `0 ≤ r < 1/C` and diverges at `r = 1/C`, confirming sharpness of both threshold and constant in Targets 3 and 4.
- At `p = 1`, Target 1 gives `E[A_∞] ≤ E[X]` with constant `1`; on `ℕ` with `A_n = ∑_{k=1}^n E[g_k | 𝓕_{k-1}]`, Target 2 recovers the sharp dual Doob constant `p`.
- At `r = 0`, `ennrealExp (0 * ⊤) = 1`, while for `r > 0` with `r c < 1`, finiteness of `(1 - r c)⁻¹` forces `A_∞ < ∞` a.s. without requiring `A_∞ < ∞` a priori.

## Layer 2: Compensator inequalities, Davis decomposition, and Burkholder–Davis–Gundy inequalities

### 2.1 Dual and compensator inequalities (Burkholder–Lenglart and Meyer–Yor)

Comparing an adapted increasing process `A` (`A 0 = 0`) with its predictable compensator `Aᵖ = compensator A 𝓕 P` reverses direction at `p = 1`: for `p ≥ 1`, `Aᵖ_∞` is controlled by `A_∞` alone while the reverse bound requires `(ΔA)^*_∞`; for `0 < r ≤ 1`, `A_∞` is controlled by `Aᵖ_∞` alone while the reverse bound requires a predictable jump majorant `D`.

**Definitions.**

- `runningSup X t ω` (`⨆ s ≤ t, ‖X s ω‖ₑ`) and `supInf X ω` (`⨆ t : ℝ≥0, ‖X t ω‖ₑ`): running and terminal suprema in `ℝ≥0∞`.
- `jumpSup X t ω` (`⨆ s ≤ t, ‖Δ (X · ω) s‖ₑ`) and `jumpSupInf X ω` (`⨆ t : ℝ≥0, ‖Δ (X · ω) t‖ₑ`): running and terminal jump suprema in `ℝ≥0∞`.

**Targets.**

1. **Running supremum API** (`runningSup_eq_supInf_stoppedProcess`): `runningSup X t ω = supInf (stoppedProcess X (fun _ ↦ t)) ω` and `⨆ s, runningSup X s ω = supInf X ω`.
2. **Convex `Lᵖ` compensator inequalities (`1 ≤ p < ∞`)** (`lintegral_rpow_compensator_le`, `lintegral_rpow_le_compensator_add_jumpSupInf`, `lintegral_rpow_variationProcess_compensator_le`): for adapted monotone right-continuous `A` with `A 0 = 0` and locally integrable variation, `E[(Aᵖ_∞)ᵖ] ≤ pᵖ E[A_∞ᵖ]` and `E[A_∞ᵖ] ≤ (2p)ᵖ (E[(Aᵖ_∞)ᵖ] + E[((ΔA)^*_∞)ᵖ])` (Dellacherie–Meyer VI.103); for signed finite-variation `A`, `E[Var(Aᵖ)_∞ᵖ] ≤ pᵖ E[Var(A)_∞ᵖ]`.
3. **Concave `Lʳ` compensator inequalities (`0 < r ≤ 1`)** (`lintegral_rpow_le_compensator_of_le_one`, `lintegral_compensator_rpow_le_add_predictableJump`): unconditionally `E[A_∞ʳ] ≤ (2 - r) E[(Aᵖ_∞)ʳ]`; if `ΔA_t ≤ D_t` a.s. for a predictable process `D`, then `E[(Aᵖ_∞)ʳ] ≤ C_r (E[A_∞ʳ] + E[(D^*_∞)ʳ])` (Lenglart–Lépingle–Pratelli).
4. **`BMO` potential comparison** (`isBMOPotential_compensator_of_isBMOPotential`, `isBMOPotential_of_compensator`): if `IsBMOPotential A C 𝓕 P` (`C ≠ ∞`), some monotone predictable compensator `B` of `A` satisfies `IsBMOPotential B (2 * C) 𝓕 P`; conversely, if `B` is a monotone predictable compensator of `A` with `IsBMOPotential B C 𝓕 P`, then `IsBMOPotential A (C + ‖(ΔA)^*_∞‖_{L^∞}) 𝓕 P`.

**Route.** Target 2: if `E[A_∞ᵖ] < ∞`, `A - Aᵖ` is a UI martingale and the monotone predictable version `B ≡ Aᵖ` satisfies `E[B_∞ - B_τ | 𝓕_τ] = E[A_∞ - A_τ | 𝓕_τ] ≤ E[A_∞ | 𝓕_τ]`, so `garsiaNeveu_predictable` (§1.3) gives `pᵖ`; similarly `E[A_∞ - A_{τ-} | 𝓕_τ] ≤ E[B_∞ + (ΔA)^*_∞ | 𝓕_τ]` and `garsiaNeveu_adapted` give `(2p)ᵖ`; the signed bound applies the monotone bound to `Var(A) = A⁺ + A⁻`. Target 3 (upper bound): `r = 1` is `E[A_∞] = E[B_∞]`. For `0 < r < 1` and `u > 0`, let `T = inf{t : B_t ≥ u}` (predictable, announced by `T_n ↑ T` with `B_{T_n} < u` on `{T_n < T}`); then `A_∞ ∧ u ≤ u 1_{B_∞ ≥ u} + A_{T-}`, taking expectations gives `E[A_∞ ∧ u] ≤ u P(B_∞ ≥ u) + E[B_∞ ∧ u]`, and integrating against `r(1 - r) u^{r-2} du` (using `∫_0^∞ (x ∧ u) r(1-r) u^{r-2} du = xʳ`) yields `(1 - r) E[B_∞ʳ] + E[B_∞ʳ] = (2 - r) E[B_∞ʳ]`. Target 3 (predictable-jump reverse bound): for `u > 0`, set `A^(u) = 1_{D ≤ u} ● A` (`ΔA^(u) ≤ u`, `A^(u) = A` and `(A^(u))ᵖ = Aᵖ` on `{D^*_∞ ≤ u}`) and `T = inf{t : A^(u)_t ≥ u}`; then `A^(u)_T ≤ 2(A_∞ ∧ u)`, giving `E[Aᵖ_∞ ∧ u] ≤ u P(D^*_∞ > u) + u P(A_∞ ≥ u) + 2 E[A_∞ ∧ u]`, and integrating against `r(1 - r) u^{r-2} du` yields `(3 - r) E[A_∞ʳ] + (1 - r) E[(D^*_∞)ʳ]`. Target 4 splits `B_∞ - B_{τ-} = (B_∞ - B_τ) + ΔB_τ` using `|ΔB_τ| ≤ C` (GeneralTheoryOfProcesses §4.8) and `A_∞ - A_{τ-} = (A_∞ - A_τ) + ΔA_τ`.

*Needs:* §1.2, §1.3; GeneralTheoryOfProcesses §0.2, §1.9, §3.4, §4.2, §4.6, §4.8; SemimartingaleIntegration §4.5; Mathlib `MeasureTheory.lintegral`, `MeasureTheory.condLExp`, `MeasureTheory.eLpNorm`, `MeasureTheory.stoppedProcess`.

**Checks.**

- For a rate-`λ` Poisson process stopped at `1` (`A_t = N_{t ∧ 1}`, `Aᵖ_∞ = λ`, `(ΔA)^*_∞ = 1_{N_1 ≥ 1}`) as `λ ↓ 0`, `E[A_∞ᵖ] = λ + O(λ²)` vs `E[(Aᵖ_∞)ᵖ] = λᵖ`: for `p > 1`, `λ ≫ λᵖ` confirms the jump term in Target 2; for `0 < r < 1`, `λ ≪ λʳ` matches Target 3 with no jump term.
- Predictability of `D` in Target 3 (`0 < r ≤ 1`) cannot be dropped: for `P(ξ = ε⁻¹) = ε`, `P(ξ = 0) = 1 - ε` at `t = 1` (`𝓕_0` trivial) and `A_t = ξ 1_{[1, ∞)}(t)`, `Aᵖ_∞ = 1` has `E[(Aᵖ_∞)^{1/2}] = 1`, whereas `E[A_∞^{1/2}] = E[((ΔA)^*_∞)^{1/2}] = ε^{1/2} → 0`.
- At `p = ∞`, `A_t = 1_{[T, ∞)}(t)` (`T ~ Exp(1)`) has `‖A_∞‖_{L^∞} = 1` and `‖Aᵖ_∞‖_{L^∞} = ‖T‖_{L^∞} = ∞`, matching the blow-up of factor `p`.

### 2.2 Continuous-time Davis decomposition and L¹ equivalence

Thresholding jumps at `|ΔM_s| > 2 (ΔM)^*_{s-}` gives pathwise summability `Var(J)_t ≤ 2 (ΔM)^*_t ≤ min(4 M^*_t, 2 [M]_t^{1/2})` and predictable jump bound `|ΔN_t| ≤ 4 (ΔM)^*_{t-}`, yielding both directions of Davis's `L¹` equivalence from one decomposition.

**Definitions.**

- `totalQuadVariation X 𝓕 P t ω`: `X 0 ω ^ 2 + semimartQuadVariation X 𝓕 P t ω`.
- `quadVariationInf X 𝓕 P ω`: `⨆ t : ℝ≥0, ENNReal.ofReal (totalQuadVariation X 𝓕 P t ω)`.
- `davisJumpProcess M t ω`: `J_t = ∑'_{s ≤ t} ΔM_s · 1_{|ΔM_s| > 2 (ΔM)^*_{s-}}`, where `(ΔM)^*_{s-} = ⨆ u < s, ‖Δ (M · ω) u‖ₑ`.

**Targets.**

1. **Pathwise summability and adaptedness of `J`** (`davisJumpProcess_hasFiniteVariation_and_var_le`): for adapted càdlàg `M`, `davisJumpProcess M` is strongly adapted, has finite variation, vanishes at `0`, and satisfies `eVariationOn (davisJumpProcess M · ω) (Set.Iic t) ≤ 2 * jumpSup M t ω` for all `t, ω`.
2. **Continuous-time Davis decomposition** (`exists_davis_decomposition`): every adapted càdlàg local martingale `M` with `M 0 = 0` decomposes as `M = N + B` with `N 0 = B 0 = 0`, where `N ∈ ℳ²_loc` is adapted càdlàg with `‖Δ (N · ω) t‖ₑ ≤ 4 * ⨆ u < t, ‖Δ (M · ω) u‖ₑ` a.s., and `B` is an adapted local martingale with `HasFiniteVariation B`, `HasLocallyIntegrableVariation B 𝓕 P` (upgrading to `HasIntegrableVariation B P` whenever `E[(ΔM)^*_∞] < ∞`), and `E[Var(B)_∞ᵖ] ≤ (2(p + 1))ᵖ E[((ΔM)^*_∞)ᵖ]` for every `1 ≤ p < ∞` (Dellacherie–Meyer VII.90).
3. **Davis's `L¹` equivalence** (`davis_inequality_upper`, `davis_inequality_lower`): universal constants `0 < c₁, C₁ < ∞` such that `c₁ E[([M]^{tot}_∞)^{1/2}] ≤ E[M^*_∞] ≤ C₁ E[([M]^{tot}_∞)^{1/2}]` for every adapted càdlàg local martingale `M` (Dellacherie–Meyer VII.91).
4. **Class D upgrade** (`isClassD_and_uniformIntegrable_of_lintegral_quadVariationInf_lt_top`): every adapted càdlàg local martingale with `E[([M]^{tot}_∞)^{1/2}] < ∞` is a uniformly integrable martingale of class D (`TauCeti.IsClassD`).

**Route.** Target 1: whenever `|ΔM_s| > 2 (ΔM)^*_{s-}`, `Δ((ΔM)^*)_s > (1/2) |ΔM_s|`, so `∑_{s ≤ t} |ΔM_s| 1_{|ΔM_s| > 2 (ΔM)^*_{s-}} ≤ 2 (ΔM)^*_t`; finite jump sums over `{|ΔM_s| ≥ ε ∧ |ΔM_s| > 2 (ΔM)^*_{s-}}` (adapted càdlàg by GeneralTheoryOfProcesses §4.9) converge uniformly on `ℝ≥0` to `davisJumpProcess M`. Target 2: by `IsLocalMartingale.exists_isLocallySquareIntegrable_add` (GeneralTheoryOfProcesses §4.9), `M = L + V` with `|ΔL| ≤ 1` and `HasLocallyIntegrableVariation V 𝓕 P`, so `jumpSup M` is locally integrable, whence `A = davisJumpProcess M` unconditionally satisfies `HasLocallyIntegrableVariation A 𝓕 P`. Set `B = A - compensator A 𝓕 P` and `N = M - B`: §2.1 Target 2 gives `‖Var(B)_∞‖_p ≤ 2(p + 1) ‖(ΔM)^*_∞‖_p` (and integrable variation when `E[(ΔM)^*_∞] < ∞`). At every predictable time `S`, `E[ΔM_S | 𝓕_{S-}] = 0` (GeneralTheoryOfProcesses §4.5) yields `|ΔAᵖ_S| = |E[Δ(M - A)_S | 𝓕_{S-}]| ≤ 2 (ΔM)^*_{S-}`, so jump exhaustion (GeneralTheoryOfProcesses §1.11) gives `|ΔN_t| ≤ 4 (ΔM)^*_{t-}` a.s., placing `N ∈ ℳ²_loc` (GeneralTheoryOfProcesses §2.6). Target 3: split off `M 0`, assume the RHS is finite (so `E[(ΔM)^*_∞] < ∞`), and decompose `M - M 0 = N + B`. For `B`, both `E[B^*_∞]` and `E[[B]_∞^{1/2}]` are `≤ E[Var(B)_∞] ≤ 4 E[(ΔM)^*_∞]`. For `N`: setting `V_t = ([N]_t + 16 ((ΔM)^*_t)²)^{1/2}` and `T(λ) = inf{t : V_t ≥ λ}` gives `[N^{T(λ)}]_∞ ≤ (V_∞ ∧ λ)²`, Doob `L²` + Markov + Tonelli (`∫_0^∞ λ⁻² (v ∧ λ)² dλ = 2 v`) yields `E[N^*_∞] ≤ 9 E[V_∞]`; symmetrically, `W_t = N^*_t + 4 (ΔM)^*_t` yields `E[[N]_∞^{1/2}] ≤ 3 E[W_∞]`. Target 4 follows from `|M_τ| ≤ M^*_∞ ∈ L¹`.

*Needs:* §2.1; GeneralTheoryOfProcesses §0.2, §1.11, §2.1, §2.5, §2.6, §2.7, §4.2, §4.5, §4.6, §4.8, §4.9; SemimartingaleIntegration §2.1, §8.2, §8.3; Mathlib `MeasureTheory.lintegral_prod`, `MeasureTheory.stoppedProcess`; Tau Ceti `TauCeti.Probability.Martingale.ClassD`.

**Checks.**

- For constant `M_t ≡ ξ ∈ L¹(𝓕_0)`, `supInf M = |ξ| = (quadVariationInf M 𝓕 P)^{1/2}`, verifying Target 3 on nonzero initial values.
- Non-example for naive threshold `|ΔM_s| > 2 M^*_{s-}`: on `t_n = 1 - 1/n` (`n ≥ 2`), the bounded piecewise-constant path `M_{t_n} = (-1)ⁿ (1 - 1/(n + 1))` has `|ΔM_{t_n}| > 2 M^*_{t_n -}` at every `n` yet `∑ |ΔM_{t_n}| = ∞`; thresholding by `2 (ΔM)^*_{s-}` prevents this divergence pathwise.
- For the symmetric Rademacher step `M_t = ε 1_{[1, ∞)}(t)`, `M^*_∞ = [M]_∞^{1/2} = 1`, checking `c₁ ≤ 1 ≤ C₁`.

### 2.3 Full Burkholder–Davis–Gundy inequalities (1 ≤ p < ∞) and predictable brackets

**Definitions.**

- `predQuadVariationInf M P 𝓕 ω`: terminal predictable quadratic variation `⟨M⟩_∞ = ⨆ t : ℝ≥0, ENNReal.ofReal (predQuadVariation M P 𝓕 t ω)` in `ℝ≥0∞`.

**Targets.**

1. **Full BDG inequalities (`1 ≤ p < ∞`)** (`bdg_upper`, `bdg_lower`, `bdg_stopped`): for every real `1 ≤ p < ∞`, there exist universal constants `0 < c_p, C_p < ∞` such that `c_p E[([M]^{tot}_∞)^{p/2}] ≤ E[(M^*_∞)ᵖ] ≤ C_p E[([M]^{tot}_∞)^{p/2}]` for every adapted càdlàg local martingale `M`, and identically for `stoppedProcess M τ` at any stopping time `τ` (Dellacherie–Meyer VII.92).
2. **Predictable-bracket bounds for `1 ≤ p ≤ 2`** (`bdg_predQuadVariation_upper_of_le_two`, `bdg_predQuadVariation_lower_of_le_two`): for adapted càdlàg `M ∈ ℳ²_loc` with `M 0 = 0`, `E[(M^*_∞)ᵖ] ≤ C_p E[⟨M⟩_∞^{p/2}]` unconditionally; if `|ΔM_t| ≤ W_t` a.s. for a predictable `W`, then `E[⟨M⟩_∞^{p/2}] ≤ C'_p (E[(M^*_∞)ᵖ] + E[(W^*_∞)ᵖ])` (Lenglart–Lépingle–Pratelli).
3. **Burkholder–Novikov–Rosenthal predictable-bracket equivalence for `2 ≤ p < ∞`** (`bdg_predQuadVariation_equiv_of_two_le`): for adapted càdlàg `M ∈ ℳ²_loc` with `M 0 = 0` and `2 ≤ p`, `c_p (E[⟨M⟩_∞^{p/2}] + E[((ΔM)^*_∞)ᵖ]) ≤ E[(M^*_∞)ᵖ] ≤ C_p (E[⟨M⟩_∞^{p/2}] + E[((ΔM)^*_∞)ᵖ])`, and in particular `c_p E[⟨M⟩_∞^{p/2}] ≤ E[(M^*_∞)ᵖ]` without jump correction.

**Route.** Target 1 (Dellacherie–Meyer VII.92): reduce to `M 0 = 0`. For `bdg_upper`, assume `E[[M]_∞^{p/2}] < ∞` (so `E[M^*_∞] < ∞` by §2.2). For any stopping time `τ` and `F ∈ 𝓕_τ`, applying `davis_inequality_upper` (§2.2) to `L = 1_F (M - M^τ)` via `M^*_∞ - M^*_{τ-} ≤ L^*_∞ + |ΔM_τ|` yields `E[M^*_∞ - M^*_{τ-} | 𝓕_τ] ≤ (C₁ + 1) E[[M]_∞^{1/2} | 𝓕_τ]`, and `garsiaNeveu_adapted` (§1.3) gives `‖M^*_∞‖_p ≤ p (C₁ + 1) ‖[M]_∞^{1/2}‖_p`. Symmetrically, `[M]_∞^{1/2} - [M]_{τ-}^{1/2} ≤ [L]_∞^{1/2} + |ΔM_τ|` and `L^*_∞ ≤ 2 M^*_∞` with `davis_inequality_lower` and `garsiaNeveu_adapted` give `bdg_lower`. Stopping preserves local martingales (GeneralTheoryOfProcesses §2.6), yielding `bdg_stopped`. Targets 2–3 apply §2.1 to `A = [M]` with `Aᵖ = ⟨M⟩` (SemimartingaleIntegration §8.3) and `ΔA = (ΔM)²`: for `1 ≤ p ≤ 2`, `r = p / 2 ∈ [1/2, 1]` uses `lintegral_rpow_le_compensator_of_le_one` and `lintegral_compensator_rpow_le_add_predictableJump` (`D = W²`); for `p ≥ 2`, `r = p / 2 ≥ 1` uses `lintegral_rpow_compensator_le`, `lintegral_rpow_le_compensator_add_jumpSupInf`, and `(ΔM)^*_∞ ≤ 2 M^*_∞`.

*Needs:* §1.3, §2.1, §2.2; GeneralTheoryOfProcesses §2.6, §4.6; SemimartingaleIntegration §2.2, §8.2, §8.3; Mathlib `MeasureTheory.stoppedProcess`, `MeasureTheory.condLExp`.

**Checks.**

- Unlike continuous local martingales (StochasticCalculus §4.3, all `p > 0`), jump BDG **fails for `0 < p < 1`**: for compensated Poisson `M_t = N_{t ∧ 1} - λ(t ∧ 1)` as `λ ↓ 0`, `E[[M]_∞^{p/2}] = λ + O(λ²)` while `E[(M^*_∞)ᵖ] ≥ e^{-λ} λᵖ ≫ λ`.
- On the same compensated Poisson process as `λ ↓ 0`, `E[⟨M⟩_∞^{p/2}] = λ^{p/2}` and `E[((ΔM)^*_∞)ᵖ] = λ + O(λ²)`: for `1 ≤ p < 2`, `λ^{p/2} ≫ λ` shows why the unguarded lower bound fails; for `p > 2`, `λ ≫ λ^{p/2}` shows why the jump term in Target 3 is essential; at `p = 2`, both equal `λ`.
- For continuous local martingales (`ΔM = 0`), `[M] = ⟨M⟩` and Target 1 agrees with StochasticCalculus §4.3 for `p ≥ 1`.

## Layer 3: Martingale spaces Hᵖ, BMO, and Fefferman duality

### 3.1 Martingale Hardy spaces Hᵖ (1 ≤ p < ∞)

A càdlàg local martingale belongs to `Hᵖ` (`1 ≤ p < ∞`) when `([M]^{tot}_∞)^{1/2} ∈ Lᵖ` (Dellacherie–Meyer VII.75–81).

**Definitions.**

- `martingaleHpENorm p M 𝓕 P`: `(∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (p / 2) ∂P) ^ (1 / p)` in `ℝ≥0∞`.
- `IsMartingaleHp p M 𝓕 P`: `IsLocalMartingale M 𝓕 P`, `StronglyAdapted 𝓕 M`, `∀ ω, IsCadlag (M · ω)`, and `martingaleHpENorm p M 𝓕 P < ∞`.
- `IsAEMartingaleHp p M 𝓕 P`: indistinguishability from a process satisfying `IsMartingaleHp p · 𝓕 P`.
- `martingaleHpSubmodule p hp P 𝓕` and `MartingaleHp p hp P 𝓕`: real submodule of `Ω →ₚ[P, 𝓕] ℝ`, with instances `instAddCommGroupMartingaleHp`, `instModuleMartingaleHp`, representative `MartingaleHp.out` (`instCoeFunMartingaleHp`), constructor `MartingaleHp.mk`, norm `instNormMartingaleHp`, normed-space instances `instNormedAddCommGroupMartingaleHp`, `instNormedSpaceMartingaleHp` (from `martingaleHp_normedSpaceCore`), and completeness `instCompleteSpaceMartingaleHp` (from `completeSpace_martingaleHp`).

**Targets.**

1. **Submodule, normed-space axioms, and `norm_mk`** (`isAEMartingaleHp_aeStronglyAdapted`, `isAEMartingaleHp_zero`, `isAEMartingaleHp_add`, `isAEMartingaleHp_smul`, `isAEMartingaleHp_mk_coe`, `martingaleHp_normedSpaceCore`, `MartingaleHp.norm_mk`): `IsAEMartingaleHp` is a vector subspace of `Ω →ₚ[P, 𝓕] ℝ`, `martingaleHpENorm` defines a norm on `MartingaleHp p hp P 𝓕`, and for `IsMartingaleHp p M 𝓕 P`, `‖MartingaleHp.mk M _‖ = (martingaleHpENorm p M 𝓕 P).toReal`.
2. **Completeness** (`completeSpace_martingaleHp`): `MartingaleHp p hp P 𝓕` is a Banach space for every `1 ≤ p < ∞` (Dellacherie–Meyer VII.75).
3. **Norm equivalences and `H² ≃ₗᵢ ℳ²`** (`martingaleHp_norm_equiv_supInf`, `martingaleHp_norm_equiv_limitProcess`, `exists_linearIsometryEquiv_martingaleHpTwo_squareIntegrable`): `‖M‖_{Hᵖ} ≍_p ‖M^*_∞‖_{Lᵖ}` for `1 ≤ p < ∞`, `‖M‖_{Hᵖ} ≍_p ‖M_∞‖_{Lᵖ}` for `1 < p < ∞`, and `MartingaleHp 2 _ P 𝓕 ≃ₗᵢ[ℝ] SquareIntegrable ℝ P 𝓕`.
4. **Stopping contraction and density** (`martingaleHpENorm_stoppedProcess_le`, `dense_bounded_martingaleHp`, `dense_squareIntegrable_martingaleH1`): stopping contracts `martingaleHpENorm`, a.s. uniformly bounded martingales (`∃ C, ∀ᵐ ω, ∀ t, |M t ω| ≤ C`) are dense in `Hᵖ` for every `1 ≤ p < ∞`, and `ℳ²` is dense in `H¹` (Dellacherie–Meyer VII.75, VII.84).

**Route.** Target 1 uses Kunita–Watanabe (SemimartingaleIntegration §8.2) and Cauchy–Schwarz at `t = 0` for Minkowski's triangle inequality, `bdg_upper` (§2.3) for definiteness, and invariance of `semimartQuadVariation` across indistinguishable adapted càdlàg martingales for `MartingaleHp.norm_mk`. Target 2: if `∑ ‖M_n‖_{Hᵖ} < ∞`, `bdg_upper` gives `∑ ‖(M_n)^*_∞‖_{Lᵖ} < ∞`, so `∑ M_n` converges uniformly on `ℝ≥0` a.s. to an adapted càdlàg martingale `M` (GeneralTheoryOfProcesses §0.2, `isCadlag_of_tendstoUniformlyOn_Iic`), and Fatou gives `‖M - ∑_{k ≤ n} M_k‖_{Hᵖ} → 0`. Target 3 combines §2.3 with Doob's `Lᵖ` inequality (GeneralTheoryOfProcesses §2.1) and `E[M_∞²] = E[M_0² + [M]_∞]` (SemimartingaleIntegration §2.1, §8.3). Target 4: stopping uses `[M^τ]_∞ = [M]_τ ≤ [M]_∞`; density truncates `M 0` by `1_{|M 0| ≤ n}`, applies `exists_davis_decomposition` (§2.2) `M - M 0 = N + B` (`B = A - Aᵖ`), stops `N` at `inf{t : (ΔM)^*_t ≥ n ∨ |N_t| ≥ n}` (`|N^{T_n}| ≤ 5 n`), truncates jumps of `A` at height `n` to form `B^(n) = A^(n) - (A^(n))ᵖ` (`|ΔB^(n)| ≤ 2 n`, GeneralTheoryOfProcesses §4.8), and stops `B^(n)` at `inf{t : |B^(n)_t| ≥ k}`.

*Needs:* §2.1, §2.2, §2.3; GeneralTheoryOfProcesses §0.2, §2.1, §2.3, §2.6, §4.8; SemimartingaleIntegration §2.1, §8.2, §8.3; Mathlib `NormedAddCommGroup.ofCore`, `NormedSpace.ofCore`, `MeasureTheory.eLpNorm`, `Dense`.

**Checks.**

- For `M_t = B_{t ∧ τ}` with `τ = inf{t : B_t = 1}`, `sup_t E[|M_t|] = 2`, yet `E[[M]_∞^{1/2}] = E[√τ] = ∞`, so `H¹ ⊊ L¹`-bounded martingales, whereas for `p > 1` Target 3 equates `Hᵖ` with `Lᵖ`-bounded martingales.
- `MartingaleHp.norm_mk` requires `IsMartingaleHp` (not merely `IsAEMartingaleHp`) because altering a path on a nonempty `P`-null set by a non-Borel indicator breaks `IsStronglyPredictable 𝓕 (leftLimProcess M)`, collapsing `stochIntegral` in `semimartQuadVariation` to `0`.
- For constant `M_t ≡ ξ ∈ Lᵖ(𝓕_0)`, `‖M‖_{Hᵖ} = ‖ξ‖_{Lᵖ}`, and at `p = 2`, `‖M‖_{H²} = ‖M_∞‖_{L²}` is an exact isometry.

### 3.2 BMO martingales, jump bounds, and John–Nirenberg inequality

**Definitions.**

- `leftValueAtZero M τ 𝓕 P ω`: `𝓕.limitProcess M P ω` on `{τ = ⊤}`, `0` on `{τ = 0}`, and `leftLimProcess M t ω` on `{τ = t > 0}`.
- `bmoENorm p M 𝓕 P`: infimum of `c ∈ ℝ≥0∞` such that `condLExp hτ.measurableSpace P (fun ω ↦ ‖𝓕.limitProcess M P ω - leftValueAtZero M τ 𝓕 P ω‖ₑ ^ p) ≤ᵐ[P] fun _ ↦ c ^ p` for every stopping time `τ`.
- `IsBMOMartingale p M 𝓕 P`: `Martingale M 𝓕 P`, `UniformIntegrable M 1 P`, `∀ ω, IsCadlag (M · ω)`, and `bmoENorm p M 𝓕 P < ∞`.
- `IsAEBMOMartingale M 𝓕 P`: indistinguishability from a process satisfying `IsBMOMartingale 2 · 𝓕 P`.
- `martingaleBMOSubmodule P 𝓕` and `MartingaleBMO P 𝓕`: real submodule of `Ω →ₚ[P, 𝓕] ℝ`, with instances `instAddCommGroupMartingaleBMO`, `instModuleMartingaleBMO`, `MartingaleBMO.out` (`instCoeFunMartingaleBMO`), `MartingaleBMO.mk`, `instNormMartingaleBMO`, `instNormedAddCommGroupMartingaleBMO`, `instNormedSpaceMartingaleBMO` (from `martingaleBMO_normedSpaceCore`), and `instCompleteSpaceMartingaleBMO` (from `completeSpace_martingaleBMO`).

**Targets.**

1. **Banach space structure** (`isAEBMOMartingale_aeStronglyAdapted`, `isAEBMOMartingale_zero`, `isAEBMOMartingale_add`, `isAEBMOMartingale_smul`, `isAEBMOMartingale_mk_coe`, `martingaleBMO_normedSpaceCore`, `completeSpace_martingaleBMO`, `MartingaleBMO.norm_mk`): `MartingaleBMO P 𝓕` is a Banach space under `BMO₂`, with `‖MartingaleBMO.mk M _‖ = (bmoENorm 2 M 𝓕 P).toReal` for `IsBMOMartingale 2 M 𝓕 P` (Dellacherie–Meyer VII.64–67).
2. **Jump and quadratic-variation characterizations** (`IsBMOMartingale.ae_jumpAt_le`, `bmoENorm_two_sq_eq_quadVariation`): for `M ∈ BMO₁`, `|ΔM_τ| ≤ ‖M‖_{BMO₁}` a.s. at every stopping time `τ`, simultaneously `|ΔM_t| ≤ ‖M‖_{BMO₁}` for all `t` a.s., and `|M_0| ≤ ‖M‖_{BMO₁}` a.s.; for `M ∈ BMO₂`, `bmoENorm 2 M 𝓕 P ^ 2` equals the least `c` with `E[[M]^{tot}_∞ - [M]^{tot}_{τ-} | 𝓕_τ] ≤ c` a.s. (Dellacherie–Meyer VII.65).
3. **John–Nirenberg inequalities** (`johnNirenberg_bmo_quadVariation`, `johnNirenberg_bmo_tail`, `johnNirenberg_bmo_exp`): for `M ∈ BMO₂` and `0 ≤ r` with `r ‖M‖_{BMO₂}² < 1`, `E[exp(r ([M]^{tot}_∞ - [M]^{tot}_{τ-})) | 𝓕_τ] ≤ (1 - r ‖M‖_{BMO₂}²)⁻¹`; for `M ∈ BMO₁` and `r > ‖M‖_{BMO₁}`, `P(sup_{t ≥ τ} |M_t - M_{τ-}| > n r | 𝓕_τ) ≤ (‖M‖_{BMO₁} / r)ⁿ`, yielding `E[exp(λ sup_{t ≥ τ} |M_t - M_{τ-}|) | 𝓕_τ] ≤ e / (1 - λ e ‖M‖_{BMO₁})` for `0 ≤ λ`, `λ e ‖M‖_{BMO₁} < 1` (Dellacherie–Meyer VII.66).
4. **Norm equivalence, `BMO ⊆ Hᵖ`, and exponential characterization** (`bmoENorm_equiv`, `IsBMOMartingale.isMartingaleHp`, `isBMOMartingale_iff_exists_exp_oscillation`): all `BMO_p` norms (`1 ≤ p < ∞`) are equivalent, every `BMO` martingale lies in `Hᵖ` for all `1 ≤ p < ∞`, and a UI càdlàg martingale lies in `BMO₂` iff `E[exp(r sup_{t ≥ τ} |M_t - M_{τ-}|) | 𝓕_τ] ≤ K` uniformly in `τ` for some `r > 0`, `K < ∞` (Dellacherie–Meyer VII.66–67, VII.71–74; Kazamaki Theorem 2.1).

**Route.** Target 1 uses conditional Minkowski, `‖M‖_{ℳ²} ≤ ‖M‖_{BMO₂}` for definiteness and completeness, and Fatou on conditional expectations. Target 2: `ΔM_τ = E[M_∞ - M_{τ-} | 𝓕_τ]` on `{0 < τ < ∞}` and `M_0 = E[M_∞ | 𝓕_0]` at `τ = 0`; the optional section theorem (GeneralTheoryOfProcesses §1.8) upgrades `|ΔM_τ| ≤ ‖M‖_{BMO₁}` to all `t` outside one null set; conditional orthogonality gives `(M_∞ - M_{τ-})² → [M]^{tot}_∞ - [M]^{tot}_{τ-}`. Target 3 (`johnNirenberg_bmo_quadVariation`): shift time by `1` to `𝓖_t = 𝓕_{(t - 1)⁺}` and `Ã_t = 0` (`t < 1`), `Ã_t = M_0² + [M]_{t - 1}` (`t ≥ 1`), which vanishes at `0` and satisfies `IsBMOPotential Ã (‖M‖_{BMO₂}²) 𝓖 P` (with `Ã_{1-} = 0` matching `τ = 0`), then apply `johnNirenberg_potential_adapted` (§1.3). Target 3 (tail/exp): set `S_0 = τ` and `S_{k+1} = inf{t ≥ S_k : |M_t - M_{S_k -}| > r}`; since `|ΔM_{S_k}| ≤ c < r`, `S_{k+1} > S_k` a.s. on `{S_k < ∞}`, Markov gives `P(S_{k+1} < ∞ | 𝓕_{S_k}) ≤ (c / r) 1_{S_k < ∞}`, induction gives `(c / r)ⁿ`, and summing at `r = 1 / λ` yields `e / (1 - λ e c)`. Target 4 integrates the geometric tail (at `r = 2 c`), evaluates `τ = 0` with §3.1 for `BMO ⊆ Hᵖ`, and uses `r x ≤ ennrealExp (r x)` for the converse of the exponential characterization.

*Needs:* §1.3, §3.1; GeneralTheoryOfProcesses §1.1, §1.2, §1.8, §2.3, §4.5; SemimartingaleIntegration §2.1, §4.1, §8.2, §8.3; Mathlib `MeasureTheory.condLExp`, `NormedAddCommGroup.ofCore`, `NormedSpace.ofCore`.

**Checks.**

- Every bounded martingale `|M_t| ≤ K` lies in `BMO` with `‖M‖_{BMO_p} ≤ 2 K` (`1 ≤ p < ∞`), and `2` is sharp (a martingale starting at `1 - ε` and jumping to `1` or `-1` at `t = 1` has `|ΔM_1| = 2 - ε → 2`).
- For Brownian motion stopped at an independent `T₁ ~ Exp(1)`, `‖M‖_{BMO₂} = 1` achieves exact equality in `johnNirenberg_bmo_quadVariation` while `M_∞` is unbounded (`ℳ^∞ ⊊ BMO`).
- Non-example for omitting the left limit (`M_∞ - M_τ` instead of `M_∞ - M_{τ-}`): a single jump `M_t = ξ 1_{[1, ∞)}(t)` (`E[ξ] = 0`, `ξ ∈ L²` unbounded) has `|ΔM_1| = |ξ|` unbounded (`M ∈ ℳ² \ BMO`), yet `M_∞ - M_τ = 0` for all `τ ≥ 1`.

### 3.3 Reverse Hölder and stochastic exponential integrability links

Stochastic exponentials enter through the linear stochastic integral equation predicate `IsStochasticExponential`, without constructing `ℰ(X)` (Dellacherie–Meyer VII.68–70; Doléans-Dade–Meyer 1979; Kazamaki Ch. 3).

**Definitions.**

- `IsStochasticExponential M Z 𝓕 P`: `Z` is a strictly positive adapted càdlàg local martingale with `Z_t > 0`, `leftLimProcess Z t > 0`, `Z 0 = 1`, `IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (leftLimProcess Z) M 𝓕 P`, and `Z_t = 1 + (leftLimProcess Z ●[𝓕, P] M)_t` for all `t` a.s.
- `stoppedLeftLim' Z τ 𝓕 P ω`: `𝓕.limitProcess Z P ω` on `{τ = ⊤}` and `leftLimProcess Z ((τ ω).untop h) ω` on `{τ ≠ ⊤}` (returning `Z_0` on `{τ = 0}` since `leftLimProcess Z 0 = Z 0`, and `Z_∞` on `{τ = ⊤}`).
- `SatisfiesReverseHolder p C Z 𝓕 P`: `condLExp hτ.measurableSpace P (fun ω ↦ (‖𝓕.limitProcess Z P ω‖ₑ / ‖stoppedLeftLim' Z τ 𝓕 P ω‖ₑ) ^ p) ≤ᵐ[P] fun _ ↦ ENNReal.ofReal C` for every stopping time `τ`.
- `SatisfiesMuckenhouptAp q C Z 𝓕 P`: `condLExp hτ.measurableSpace P (fun ω ↦ (‖Filtration.stoppedValue' Z τ 𝓕 P ω‖ₑ / ‖𝓕.limitProcess Z P ω‖ₑ) ^ (1 / (q - 1))) ≤ᵐ[P] fun _ ↦ ENNReal.ofReal C` for every stopping time `τ`.

**Targets.**

1. **`BMO` implies UI, `(R_p)`, and `(A_q)`** (`isStochasticExponential_uniformIntegrable_and_reverseHolder_of_bmo`): if `M ∈ BMO₂`, `M 0 = 0`, `ΔM ≥ -1 + δ` (`δ > 0`), and `IsStochasticExponential M Z 𝓕 P`, then `Z` is a UI martingale with `Z_∞ > 0` a.s. satisfying `SatisfiesReverseHolder p C Z 𝓕 P` and `SatisfiesMuckenhouptAp q C' Z 𝓕 P` for some `p, q > 1` (Dellacherie–Meyer VII.68–70; Doléans-Dade–Meyer 1979).
2. **Converse from `(R_p)`** (`isBMOMartingale_of_reverseHolder`): if a strictly positive UI stochastic exponential `Z` of `M` (`M 0 = 0`) satisfies `SatisfiesReverseHolder p C Z 𝓕 P` (`p > 1`) and `δ Z_{t-} ≤ Z_t` (`δ > 0`), then `IsBMOMartingale 2 M 𝓕 P` (Doléans-Dade–Meyer 1979; Kazamaki Theorem 3.4).
3. **Converse from `(A_q)`** (`isBMOMartingale_of_muckenhouptAp`): if a strictly positive UI stochastic exponential `Z` of `M` (`M 0 = 0`) satisfies `SatisfiesMuckenhouptAp q C Z 𝓕 P` (`q > 1`) and `δ Z_{t-} ≤ Z_t ≤ K Z_{t-}` (`0 < δ`, `1 ≤ K`), then `IsBMOMartingale 2 M 𝓕 P`.
4. **Gehring self-improvement** (`gehring_self_improvement`): every strictly positive UI càdlàg martingale `Z` (`Z_t > 0`, `Z_{t-} > 0`, `Z_∞ > 0` a.s.) satisfying `SatisfiesReverseHolder p C Z 𝓕 P` (`p > 1`) satisfies `SatisfiesReverseHolder q C' Z 𝓕 P` for some `q > p` (Doléans-Dade–Meyer 1979).

**Route.** Target 1 (Doléans-Dade–Meyer 1979; Dellacherie–Meyer VII.68–70): since `Z_t / Z_{t-} = 1 + ΔM_t ∈ [δ, 1 + ‖M‖_{BMO₁}]`, Itô's formula (SemimartingaleIntegration §9.1) gives `log Z_t = M_t - B_t` where `B_t = (1/2) ⟨M^c⟩_t + ∑_{s ≤ t} (ΔM_s - log(1 + ΔM_s))` satisfies `B_∞ - B_{τ-} ≤ C_δ ([M]^{tot}_∞ - [M]^{tot}_{τ-})`. Combining `johnNirenberg_bmo_exp` on `-M` and `johnNirenberg_bmo_quadVariation` on `B` (§3.2) via Cauchy–Schwarz yields `E[(Z_τ / Z_σ)^r | 𝓕_τ] ≤ C₁` for small `r > 0` uniformly over stopping times `τ ≤ σ`, giving `Z_∞ > 0` a.s. and `(A_q)` for `q = 1 + 1 / r` by Fatou. On a localizing sequence `S_n ↑ ∞` making `Z^{S_n}` a martingale, conditional Markov gives `P(Z^{S_n}_{S_n} ≥ a Z^{S_n}_σ | 𝓕_σ) ≥ 1 / 2` (`a = (2 C₁)^{-1/r}`), and the Gehring stopping-time argument at `T_λ = inf{t ≥ τ : Z^{S_n}_t > λ Z^{S_n}_τ}` using `Z_t / Z_{t-} ≤ 1 + ‖M‖_{BMO₁}` yields `E[(Z^{S_n}_{S_n} / Z^{S_n}_τ)^{1 + ε} | 𝓕_τ] ≤ C` uniformly in `n`, establishing UI and `(R_{1 + ε})`. Target 2: conditional Jensen on `(R_p)` gives `Z_τ / Z_{τ-} ≤ C^{1/p}` automatically, so `1 + ΔM_t ∈ [δ, C^{1/p}]`. For any stopping time `τ`, set `σ = inf{t ≥ τ : Z_t ≤ (1/2) Z_τ}`; then `Z_{s-} ≥ (1/2) Z_τ` on `(τ, σ]`, so Itô's formula on `(Z_t / Z_τ)^p` using `(1 + x)^p - 1 - p x ≥ c_0 x²` bounds `E[[M]_σ - [M]_τ | 𝓕_τ] ≤ K_1`. Meanwhile `Z_τ = E[Z_∞ 1_{σ = ∞} | 𝓕_τ] + E[Z_σ 1_{σ < ∞} | 𝓕_τ] ≤ (C^{1/p} / δ) Z_τ P(σ = ∞ | 𝓕_τ)^{1 - 1/p} + (1/2) Z_τ` forces `P(σ < ∞ | 𝓕_τ) ≤ 1 - η < 1`; iterating `σ_{k+1} = inf{t ≥ σ_k : Z_t ≤ (1/2) Z_{σ_k}}` and summing `K_1 (1 - η)^k` yields `E[[M]_∞ - [M]_τ | 𝓕_τ] ≤ K_1 / η`, hence `M ∈ BMO₂` by §3.2 Target 2. Target 3 applies Jensen to `log` and Itô's formula to `-log Z` using `x - log(1 + x) ≥ c_{δ, K} x²` on `[δ - 1, K - 1]`. Target 4: normalize `Y_t = Z_t / Z_{τ-}` on `t ≥ τ` and set `T_λ = inf{t ≥ τ : Y_t > λ}` (`λ > 1`); then `Y_{T_λ -} ≤ λ` (including at `T_λ = τ` where `Y_{τ-} = 1 < λ`), so `(R_p)` at `T_λ` gives `E[Y_∞^p 1_{Y_∞ > λ} | 𝓕_τ] ≤ C λ^p P(T_λ < ∞ | 𝓕_τ) ≤ 2 C λ^{p - 1} E[Y_∞ 1_{Y_∞ > λ / 2} | 𝓕_τ]`. Integrating directly against `ε λ^{ε - 1} dλ` over `[1, R]` via `u = λ / 2` yields `E[Y_∞^p (Y_∞ ∧ R)^ε | 𝓕_τ] ≤ E[Y_∞^p | 𝓕_τ] + (2^{p + ε} C ε / (p + ε - 1)) E[Y_∞^p (Y_∞ ∧ R)^ε | 𝓕_τ]`; choosing `ε > 0` with `2^{p + ε} C ε / (p + ε - 1) < 1 / 2`, absorbing the finite RHS term, and letting `R → ∞` yields `(R_{p + ε})`.

*Needs:* §3.2; GeneralTheoryOfProcesses §1.2, §2.3, §2.5, §2.6; SemimartingaleIntegration §5.3, §5.4, §8.2, §8.3, §8.5, §9.1; Mathlib `MeasureTheory.condLExp`, `Real.log`.

**Checks.**

- Boundary behavior of `stoppedLeftLim'`: at `τ ≡ 0`, `stoppedLeftLim' Z 0 𝓕 P = Z_0 = 1` (nonzero denominator), and at `τ ≡ ⊤`, `stoppedLeftLim' Z ⊤ 𝓕 P = Z_∞` (so `(Z_∞ / Z_∞)^p = 1 ≤ C`, whereas raw `leftLimProcess` would force `Z_∞ ∈ L^∞` on geometric Brownian motion).
- Why `(R_p)` uses `Z_{τ-}`: on a single jump `Z_1 = ξ ≥ 1/2` (`E[ξ] = 1`, `E[ξ^p] < ∞`, `E[ξ^q] = ∞` for `q > p`) at `t = 1`, testing `τ = 1` forces `ξ^p ≤ C` under `Z_{τ-}`, ruling out unbounded jumps that would defeat Target 2 and Target 4.
- Non-example for dropping the upper jump bound in Target 3: `Z_1 = n` with probability `c / n^{p+2}` (`n ≥ 1`) satisfies `(A_q)` for every `q > 1` (`Z_1 ≥ 1`), yet `ΔM_1 = Z_1 - 1` is unbounded so `M ∉ BMO`.

### 3.4 Continuous-time Fefferman inequality and (H¹)* ≃ BMO duality

**Definitions.**

- `covariationVarInf M N 𝓕 P ω`: `‖M 0 ω * N 0 ω‖ₑ + eVariationOn (semimartCovariation M N 𝓕 P · ω) Set.univ` in `ℝ≥0∞`.
- `feffermanPairing M N 𝓕 P`: `∫ ω, (M 0 ω * N 0 ω + 𝓕.limitProcess (semimartCovariation M N 𝓕 P) P ω) ∂P`.
- `feffermanDualCLM P 𝓕`: the continuous linear map `MartingaleBMO P 𝓕 →L[ℝ] StrongDual ℝ (MartingaleHp 1 le_rfl P 𝓕)` constructed via `LinearMap.mkContinuous` from `feffermanPairing_add_left`, `feffermanPairing_smul_left`, `feffermanPairing_add_right`, `feffermanPairing_smul_right`, and `norm_feffermanPairing_le`.
- `feffermanDualEquiv P 𝓕`: the Banach space isomorphism `MartingaleBMO P 𝓕 ≃L[ℝ] StrongDual ℝ (MartingaleHp 1 le_rfl P 𝓕)` constructed from `bijective_feffermanDualCLM` and `continuous_invFun_feffermanDualCLM`.

**Targets.**

1. **Unweighted and weighted Fefferman inequalities** (`fefferman_inequality`, `weighted_fefferman_inequality`): for `M ∈ H¹`, `N ∈ BMO₂`, and predictable `H`, `E[|M_0 N_0| + ∫_{(0, ∞)} |d[M, N]_s|] ≤ √2 ‖M‖_{H¹} ‖N‖_{BMO₂}` and `E[|H_0 M_0 N_0| + ∫_{(0, ∞)} |H_s| |d[M, N]_s|] ≤ √2 E[(H_0² M_0² + ∫_{(0, ∞)} H_s² d[M]_s)^{1/2}] ‖N‖_{BMO₂}` (Dellacherie–Meyer VII.82).
2. **Product local martingale and pairing properties** (`isLocalMartingale_mul_sub_covariation_of_H1_BMO`, `feffermanPairing_eq_integral_mul_of_isSquareIntegrable`, `feffermanPairing_add_left`, `feffermanPairing_smul_left`, `feffermanPairing_add_right`, `feffermanPairing_smul_right`, `norm_feffermanPairing_le`, `norm_feffermanDualCLM_le`): for `M ∈ H¹` and `N ∈ BMO`, `M N - M_0 N_0 - [M, N]` is a local martingale (upgrading to a UI martingale when `M ∈ ℳ²`), `feffermanPairing M N 𝓕 P = E[M_∞ N_∞]` on `ℳ² × BMO`, and `‖feffermanDualCLM P 𝓕 N‖ ≤ √2 ‖N‖`.
3. **Continuous-time Fefferman duality `(H¹)* ≃ BMO`** (`bmoENorm_one_le_three_mul_norm_feffermanDualCLM`, `bijective_feffermanDualCLM`, `continuous_invFun_feffermanDualCLM`, `feffermanDualEquiv_apply`): `‖N‖_{BMO₁} ≤ 3 ‖feffermanDualCLM P 𝓕 N‖`, and `feffermanDualEquiv P 𝓕` is a topological linear isomorphism with `feffermanDualEquiv P 𝓕 N M = feffermanPairing M N 𝓕 P` (Dellacherie–Meyer VII.83–89).
4. **Reflexive duality `(Hᵖ)* ≃ H^q`** (`martingaleHp_dual_equiv`): for `1 < p, q < ∞` with `p⁻¹ + q⁻¹ = 1`, `MartingaleHp q _ P 𝓕 ≃L[ℝ] StrongDual ℝ (MartingaleHp p _ P 𝓕)` via `(N, M) ↦ E[M_∞ N_∞]`.

**Route.** Target 1: for bounded predictable `H` (passing to general `H` by monotone convergence on `|H| ∧ k`), set `A_t = (H_0² M_0² + ∫_{(0, t]} H_s² d[M]_s)^{1/2}` (adapted, monotone, right-continuous, `A_0 = |H_0 M_0|`). Replacing `A_t` by `A_t + ε`, Kunita–Watanabe and Cauchy–Schwarz split the expectation into `(E[(A_0 + ε)^{-1} A_0² + ∫ (A_s + ε)^{-1} d(A_s²)])^{1/2} ≤ √2 E[A_∞]^{1/2}` (from `(b² - a²) / b ≤ 2(b - a)`) times `(E[A_0 [N]^{tot}_∞ + ∫ ([N]^{tot}_∞ - [N]^{tot}_{u-}) dA_u])^{1/2} ≤ ‖N‖_{BMO₂} E[A_∞]^{1/2}` (by Tonelli and §3.2 Target 2); letting `ε ↓ 0` yields both inequalities. Target 2 uses Itô's product formula (SemimartingaleIntegration §8.2) and `E[M_∞ N_∞] = E[M_0 N_0 + [M, N]_∞]` on `ℳ²`. Target 3: any `φ ∈ (H¹)*` of norm `K` restricts to `ℳ²`, so Riesz representation (SemimartingaleIntegration §2.1) yields a unique `N ∈ ℳ²` with `φ M = E[M_∞ N_∞]` on `ℳ²`. Testing `M^(0) = 1_{F_1} sgn(N_0)` (`F_1 ⊆ {τ = 0}`), `M^(1) = U - U^τ` for `U_t = E[1_F sgn(N_∞ - N_τ) | 𝓕_t]` (`‖M^(1)‖_{H¹} ≤ P(F)` by conditional variance), and compensated single jump `M^(2) = A - Aᵖ` (`A_t = 1_{F_2} sgn(ΔN_τ) 1_{t ≥ τ}`, `F_2 ⊆ {0 < τ < ∞}`, `‖M^(2)‖_{H¹} ≤ 2 P(F_2)`, `E[[Aᵖ, N]_∞] = 0` via GeneralTheoryOfProcesses §4.5) yields `‖N‖_{BMO₁} ≤ 3 K`, hence `N ∈ BMO₂` by `bmoENorm_equiv` (§3.2), and density of `ℳ²` (§3.1) identifies `φ = feffermanDualCLM P 𝓕 N`. Target 4 transfers `MeasureTheory.Lp.dualEquiv` (`TauCeti.MeasureTheory.Function.Lp.Dual`) along `martingaleHp_norm_equiv_limitProcess` (§3.1).

*Needs:* §1.1, §1.2, §3.1, §3.2; GeneralTheoryOfProcesses §1.11, §2.3, §4.1, §4.5, §4.6; SemimartingaleIntegration §2.1, §8.2, §8.3; Mathlib `StrongDual`, `ContinuousLinearEquiv`, `LinearMap.mkContinuous`, `InnerProductSpace.toDual`; Tau Ceti `TauCeti.MeasureTheory.Function.Lp.Duality`, `TauCeti.MeasureTheory.Function.Lp.Dual`.

**Checks.**

- Non-example showing `M N - M_0 N_0 - [M, N]` need not be a UI martingale for general `M ∈ H¹`, `N ∈ BMO`: take `N_t = B_{t ∧ 1}` (`‖N‖_{BMO₂} = 1`), an independent fair sign `ε ∈ {-1, 1}` revealed at `t = 2`, and `M_t = ε (e^{B_1² / 2} / (1 + B_1²)) 1_{[2, ∞)}(t)`. Then `M ∈ H¹` (`‖M‖_{H¹} = √(π / 2)`) and `[M, N] ≡ 0`, yet `E[|M_2 N_2|] = (2 π)^{-1/2} ∫ |x| / (1 + x²) dx = ∞`.
- For `M = N = B_{· ∧ T₁}` (`T₁ ~ Exp(1)`), `E[Var([M, N])_∞] = 1`, `‖M‖_{H¹} = √π / 2`, `‖N‖_{BMO₂} = 1`, verifying `1 ≤ √(π / 2)`.
- On a non-atomic filtration, `H¹` is non-reflexive (its dual `BMO` contains `L^∞(𝓕_∞)`), whereas `Hᵖ` is reflexive for `1 < p < ∞` by Target 4.

## Layer 4: Semimartingale spaces ℋᵖ (1 ≤ p ≤ ∞) and ℋ¹–BMO duality

### 4.1 Semimartingale spaces ℋᵖ (1 ≤ p ≤ ∞) and canonical decomposition equivalence

A semimartingale `X` belongs to `ℋᵖ` (`1 ≤ p ≤ ∞`) when it admits a decomposition `X = X_0 + M + A` (`M 0 = A 0 = 0`) with `(X_0² + [M]_∞)^{1/2} ∈ Lᵖ` and `Var(A)_∞ ∈ Lᵖ`.

**Definitions.**

- `semimartHpDecompCost p X M A 𝓕 P`: `eLpNorm (fun ω ↦ (ENNReal.ofReal (X 0 ω ^ 2) + ⨆ t, ENNReal.ofReal (semimartQuadVariation M 𝓕 P t ω)) ^ (1 / 2 : ℝ)) p P + eLpNorm (fun ω ↦ eVariationOn (A · ω) Set.univ) p P`.
- `semimartHpENorm p X 𝓕 P`: infimum of `semimartHpDecompCost p X M A 𝓕 P` over all `IsSemimartingaleDecomposition X M A 𝓕 P`.
- `IsSemimartingaleHp p X 𝓕 P`: `IsSemimartingale X 𝓕 P` and `semimartHpENorm p X 𝓕 P < ∞`.
- `IsAESemimartingaleHp p X 𝓕 P`: indistinguishability from a process satisfying `IsSemimartingaleHp p · 𝓕 P`.
- `semimartingaleHpSubmodule p hp P 𝓕` and `SemimartingaleHp p hp P 𝓕`: real submodule of `Ω →ₚ[P, 𝓕] ℝ`, with instances `instAddCommGroupSemimartingaleHp`, `instModuleSemimartingaleHp`, `SemimartingaleHp.out` (`instCoeFunSemimartingaleHp`), `SemimartingaleHp.mk`, `instNormSemimartingaleHp`, `instNormedAddCommGroupSemimartingaleHp`, `instNormedSpaceSemimartingaleHp` (from `semimartingaleHp_normedSpaceCore`), and `instCompleteSpaceSemimartingaleHp` (from `completeSpace_semimartingaleHp`).

**Targets.**

1. **Banach space structure and `norm_mk`** (`isAESemimartingaleHp_aeStronglyAdapted`, `isAESemimartingaleHp_zero`, `isAESemimartingaleHp_add`, `isAESemimartingaleHp_smul`, `isAESemimartingaleHp_mk_coe`, `semimartingaleHp_normedSpaceCore`, `completeSpace_semimartingaleHp`, `SemimartingaleHp.norm_mk`): `SemimartingaleHp p hp P 𝓕` is a Banach space for every `1 ≤ p ≤ ∞`, with `‖SemimartingaleHp.mk X _‖ = (semimartHpENorm p X 𝓕 P).toReal` for `IsSemimartingaleHp p X 𝓕 P` (Dellacherie–Meyer VII.98–100).
2. **Specialness** (`IsSemimartingaleHp.isSpecialSemimartingale`): every `X ∈ ℋᵖ` (`1 ≤ p ≤ ∞`) is a special semimartingale.
3. **Canonical decomposition equivalence (`1 ≤ p < ∞`)** (`semimartHpENorm_canonical_equiv`): for `X ∈ ℋᵖ` (`1 ≤ p < ∞`) with canonical decomposition `X = X_0 + N + B` (`B` predictable), `‖X‖_{ℋᵖ} ≤ j_p(N, B) ≤ (2p + 1) ‖X‖_{ℋᵖ}` (Dellacherie–Meyer VII.99–100).
4. **Maximal `Lᵖ` bound and terminal convergence** (`semimartingaleHp_supInf_le`, `semimartingaleHp_ae_tendsto_limitProcess`): for `1 ≤ p < ∞`, `‖X^*_∞‖_{Lᵖ} ≤ C_p ‖X‖_{ℋᵖ}` and `X_t → 𝓕.limitProcess X P` a.s. and in `Lᵖ`.

**Route.** Target 2: `Var(A)_∞ ∈ Lᵖ ⊆ L¹` gives `HasLocallyIntegrableVariation A 𝓕 P`, which is `IsSpecialSemimartingale` (SemimartingaleIntegration §3.2). Target 3: any finite-cost decomposition `X = X_0 + M + A` has canonical decomposition `N = M + (A - Aᵖ)`, `B = Aᵖ`; §2.1 Target 2 gives `‖Var(B)_∞‖_p ≤ p ‖Var(A)_∞‖_p`, while `[A - Aᵖ]_∞^{1/2} ≤ Var(A - Aᵖ)_∞ ≤ Var(A)_∞ + Var(B)_∞` gives `j_p(N, B) ≤ (2p + 1) j_p(M, A)`. Target 4 combines `bdg_upper` (§2.3) with `A^*_∞ ≤ Var(A)_∞` and DCT. Target 1: triangle inequality adds decompositions; for `SemimartingaleHp.norm_mk`, if `X ≡ᵐ[P] Y` are both semimartingales, swapping `Y`'s decomposition onto the `P`-null set `{∃ t, X t ≠ Y t} ∈ 𝓕 0` preserves `IsSemimartingaleDecomposition` and `semimartHpDecompCost`; completeness sums nearly optimal decompositions `X_n = (X_n)_0 + M_n + A_n` with `∑ j_p(M_n, A_n) < ∞` (using uniform càdlàg limits from GeneralTheoryOfProcesses §0.2).

*Needs:* §2.1, §2.3, §3.1; GeneralTheoryOfProcesses §0.2, §4.2, §4.6; SemimartingaleIntegration §3.1, §3.2, §8.2, §8.3; Mathlib `MeasureTheory.eLpNorm`, `NormedAddCommGroup.ofCore`, `NormedSpace.ofCore`.

**Checks.**

- Failure of canonical equivalence at `p = ∞`: `A_t = 1_{[T₁, ∞)}(t)` (`T₁ ~ Exp(1)`) has `‖A‖_{ℋ^∞} ≤ 1`, whereas its canonical predictable drift `Aᵖ_t = t ∧ T₁` has `‖Var(Aᵖ)_∞‖_{L^∞} = ‖T₁‖_{L^∞} = ∞`.
- `SemimartingaleHp.norm_mk` requires `IsSemimartingaleHp`: modifying `Y_t = t ∧ 1` on a nonempty `P`-null set to `1_{t ∈ ℚ}` leaves `IsAESemimartingaleHp` true while making `IsSemimartingaleDecomposition` empty (`semimartHpENorm = ⊤`, `.toReal = 0 ≠ 1`).
- For deterministic continuous finite-variation `f` (`f 0 = 0`), `‖f‖_{ℋᵖ} = Var_{[0, ∞)}(f)` for all `1 ≤ p ≤ ∞`.

### 4.2 Stopping, Émery's inequalities, and prelocal ℋᵖ characterization

**Definitions.**

- `Prelocally p 𝓕 X P`: existence of `τ : ℕ → Ω → WithTop ℝ≥0` (`IsLocalizingSequence 𝓕 τ P`) with `p (stoppedProcessBefore X (τ n))` for every `n`.
- `bmoSemimartENorm Y 𝓕 P`: infimum of `bmoENorm 2 (fun t ω ↦ Y 0 ω + N t ω) 𝓕 P + c` over canonical predictable-drift decompositions `IsSemimartingaleDecomposition Y N B 𝓕 P` (`IsStronglyPredictable 𝓕 B`) and `IsBMOPotential (variationProcess B 0) c 𝓕 P`.
- `IsBMOSemimartingale Y 𝓕 P`: `IsSpecialSemimartingale Y 𝓕 P` and `bmoSemimartENorm Y 𝓕 P < ∞`.

**Targets.**

1. **Stopping contraction and Émery's `ℋᵖ` inequalities** (`semimartHpENorm_stoppedProcess_le`, `emery_inequality_bdd`, `emery_inequality_holder`): for `1 ≤ p ≤ ∞`, stopping contracts `ℋᵖ`, bounded predictable `|H| ≤ C` gives `‖H ● X‖_{ℋᵖ} ≤ C ‖X‖_{ℋᵖ}`, and for `1 ≤ p, q, r ≤ ∞` with `p⁻¹ + q⁻¹ = r⁻¹` and `H^*_∞ ∈ L^q`, `IsSemimartIntegrable`, `H ● X ∈ ℋʳ`, and `‖H ● X‖_{ℋʳ} ≤ ‖H^*_∞‖_{L^q} ‖X‖_{ℋᵖ}` (Dellacherie–Meyer VII.101).
2. **`BMO` stability and multiplier inequalities** (`bmoENorm_semimartIntegral_le`, `emery_bmo_multiplier_inequality`, `emery_h1_bmo_estimate`): bounded predictable `|H| ≤ C` maps `BMO₂ → BMO₂` with norm `≤ C` and maps `H¹ × BMO₂` with `E[Var([H ● M, N])_∞] ≤ √2 C ‖M‖_{H¹} ‖N‖_{BMO₂}`; for `1 ≤ p < ∞` and predictable `H` with `H^*_∞ ∈ Lᵖ`, `H` is integrable against `N ∈ BMO₂` and `Y ∈ BMO_semimart` with `‖H ● N‖_{Hᵖ} ≤ C_p ‖H^*_∞‖_{Lᵖ} ‖N‖_{BMO₂}` and `‖H ● Y‖_{ℋᵖ} ≤ C_p ‖H^*_∞‖_{Lᵖ} ‖Y‖_{BMO_semimart}` (Dellacherie–Meyer VII.103).
3. **Prelocal `ℋ^∞` and local `ℋ¹` characterizations** (`isSemimartingale_iff_prelocally_semimartingaleHInf`, `isSpecialSemimartingale_iff_locally_semimartingaleH1`, `locally_semimartingaleHInf_of_bdd_jump`): an adapted càdlàg process with `X 0 = 0` is a semimartingale iff `Prelocally (IsSemimartingaleHp ∞ · 𝓕 P) 𝓕 X P`, is a special semimartingale iff `Locally (IsSemimartingaleHp 1 · 𝓕 P) 𝓕 X P`, and every bounded-jump semimartingale vanishing at `0` is locally in `ℋ^∞` (Dellacherie–Meyer VII.102).

**Route.** Target 1: `[H ● M]_∞ ≤ (H^*_∞)² [M]_∞` (SemimartingaleIntegration §8.5) and `Var(H ● A)_∞ ≤ H^*_∞ Var(A)_∞` (GeneralTheoryOfProcesses §4.1), followed by Hölder for `(p, q, r)`. Target 2: `bmoENorm_semimartIntegral_le` follows from `∫_{[τ, ∞)} H² d[N] ≤ C² ([N]_∞ - [N]_{τ-})`; `emery_h1_bmo_estimate` combines `emery_inequality_bdd` with `fefferman_inequality` (§3.4). For `emery_bmo_multiplier_inequality`: let `H^{*+}_u = lim_{v ↓ u} runningSup H v` (adapted right-continuous nondecreasing by the début theorem, GeneralTheoryOfProcesses §1.7, with `H^{*+}_∞ = H^*_∞`); at `p = 1`, for any `L ∈ BMO₂` (`‖L‖_{BMO₂} ≤ 1`), Tonelli with `E[Var([N, L])_∞ - Var([N, L])_{u-} | 𝓕_u] ≤ ‖N‖_{BMO₂} ‖L‖_{BMO₂}` gives `|E[[H ● N, L]_∞]| ≤ ‖H^*_∞‖_{L¹} ‖N‖_{BMO₂}`, hence `‖H ● N‖_{H¹} ≤ C₁ ‖H^*_∞‖_{L¹} ‖N‖_{BMO₂}` by Fefferman duality (§3.4). To extrapolate to `1 < p < ∞`, test the predictable integrand `1_F 1_{]]τ, ∞[[} H` to bound `A_∞ - A_τ` (for `A_t = [H ● N]_t^{1/2}` or `∫_{(0, t]} |H| dVar(B)`), bound the single jump at `τ` separately (`ΔA_τ ≤ |H_τ| |ΔN_τ| ≤ H^*_∞ ‖N‖_{BMO₂}` by §3.2, respectively `|H_τ| ΔVar(B)_τ ≤ H^*_∞ c`), and apply `garsiaNeveu_adapted` (§1.3); truncating `H_n = H 1_{|H| ≤ n}` yields `IsSemimartIntegrable` by dominated convergence in `ℋᵖ`. Target 3: write `X = N + A` (`|ΔN| ≤ 1`, GeneralTheoryOfProcesses §4.9) and stop at `τ_n = inf{t : [N]_t ≥ n ∨ Var(A)_t ≥ n}` so `X^{τ_n -} = N^{τ_n} + (A^{τ_n -} - ΔN_{τ_n} 1_{[[τ_n, ∞[[}) ∈ ℋ^∞`; conversely gluing single jumps at `τ_n` recovers `IsSemimartingale`.

*Needs:* §1.3, §3.1, §3.2, §3.4, §4.1; GeneralTheoryOfProcesses §1.7, §2.5, §4.1, §4.2, §4.9; SemimartingaleIntegration §3.1, §3.2, §3.3, §5.3, §5.4, §8.5; Mathlib `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `ProbabilityTheory.Locally`, `ProbabilityTheory.IsLocalizingSequence`.

**Checks.**

- Why Target 3 needs `Prelocally`: for `T₁ ~ Exp(1)` and independent `ξ ≥ 0` with `E[ξ] = ∞` revealed at `T₁`, `X_t = ξ 1_{[T₁, ∞)}(t)` has `X^{T₁ -} = 0 ∈ ℋ^∞`, yet for every stopping time `τ` with `P(τ ≥ T₁) > 0`, `E[Var(X^τ)_∞] = ∞`, so `X` is neither locally in `ℋ¹` nor special.
- For `H ≡ 1` and `X_0 = 0`, `1 ● X = X` achieves exact equality in `emery_inequality_bdd` with constant `1`.

### 4.3 ℋ¹–BMO duality and Yor–Émery dual norm characterization of ℋ¹

**Definitions.**

- `yorEmeryENorm X 𝓕 P`: `⨆ (t : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 H) (_ : ∀ s ω, |H s ω| ≤ 1), ∫⁻ ω, ‖H 0 ω * X 0 ω + (H ●[𝓕, P] X) t ω‖ₑ ∂P`.

**Targets.**

1. **Yor–Émery and simple-process characterizations of `ℋ¹`** (`yorEmeryENorm_eq_iSup_limitProcess`, `yorEmeryENorm_equiv_semimartHpENorm`, `isSemimartingaleHp_one_iff_yorEmeryENorm_lt_top`, `isSemimartingaleHp_one_iff_simpleProcess_L1_bdd`): on `ℋ¹`, `yorEmeryENorm` equals `sup_{|H| ≤ 1} E[|H_0 X_0 + (H ● X)_∞|]`; for every semimartingale `X`, `c ‖X‖_{ℋ¹} ≤ yorEmeryENorm X 𝓕 P ≤ C ‖X‖_{ℋ¹}`; and an adapted càdlàg process `X` lies in `ℋ¹` iff `sup_{|V| ≤ 1, t ≥ 0} E[|V_0 X_0 + (V ● X)_t|] < ∞` over simple processes `V : SimpleProcess ℝ 𝓕` (Dellacherie–Meyer VII.104).
2. **Semimartingale Fefferman inequality** (`semimart_fefferman_inequality`): for `X ∈ ℋ¹` with canonical decomposition `X = X_0 + M + A` (`A` predictable) and `N ∈ BMO₂`, `E[|X_0 N_0| + ∫_{(0, ∞)} |d[X, N]_s|] ≤ √2 ‖X‖_{ℋ¹} ‖N‖_{BMO₂}` and `feffermanPairing X N 𝓕 P = feffermanPairing (X_0 + M) N 𝓕 P` (Dellacherie–Meyer VII.104).
3. **Complemented martingale summand and `ℋ¹`–`BMO` duality** (`semimartingaleH1_martingale_projection`, `semimartingaleH1_bmo_dual_functional`, `semimartingaleH1_normed_by_bmo_and_predictable`): canonical decomposition induces a continuous projection `π : ℋ¹ →L H¹` with right inverse `ι : H¹ →L ℋ¹` (`‖ι‖ ≤ 1`); every `N ∈ BMO` and predictable `|K| ≤ C` yield `φ ∈ (ℋ¹)*` with `‖φ‖ ≤ C₀ (‖N‖ + C)` acting by `feffermanPairing (X_0 + M) N 𝓕 P + E[∫_{(0, ∞)} K dA]`; unit pairs `(N, K)` norm `ℋ¹`; and every `ψ ∈ (ℋ¹)*` restricts on `H¹` to a unique `N ∈ BMO` (Dellacherie–Meyer VII.103–105).

**Route.** Target 1: `yorEmeryENorm X ≤ C ‖X‖_{ℋ¹}` combines `emery_inequality_bdd` (§4.2) with `semimartingaleHp_supInf_le` (§4.1). Conversely, if `yorEmeryENorm X < ∞`, testing Rademacher step integrands along refining partitions `partitionIic (φ m) t` (SemimartingaleIntegration §8.2) with Khintchine's inequality (`TauCeti.rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment`) and Fatou bounds `E[[X]_t^{1/2}] ≤ kahaneConst 1 2 · yorEmeryENorm X`, forcing `X` to be special (SemimartingaleIntegration §3.2) with canonical decomposition `X = X_0 + M + A`. Testing `H_0 = sgn(X_0)` bounds `E[|X_0|]`, testing the predictable sign `K` of `A` (GeneralTheoryOfProcesses §4.7) localized on `M` bounds `E[Var(A)_∞] ≤ yorEmeryENorm X`, and repeating Rademacher–Khintchine–Fatou on `M` bounds `E[[M]_∞^{1/2}]`. For `isSemimartingaleHp_one_iff_simpleProcess_L1_bdd`, restricting to `V.valueBot = 0` yields `IsGoodIntegrator` (hence `IsSemimartingale` by Bichteler–Dellacherie, SemimartingaleIntegration §6.4), and approximating any predictable `|H| ≤ 1` in ucp by simple `|V_n| ≤ 1` (SemimartingaleIntegration §5.3) with Fatou bounds `yorEmeryENorm X ≤ C`. Target 2: for any decomposition `X = (X_0 + M') + A'`, `E[Var([A', N])_∞] ≤ ‖N‖_{BMO₁} E[Var(A')_∞] ≤ √2 ‖N‖_{BMO₂} E[Var(A')_∞]` (§3.2) adds to `fefferman_inequality` (§3.4) before taking `inf`; on canonical predictable `A`, `E[[A, N]_∞] = 0` by GeneralTheoryOfProcesses §4.5. Target 3 pairs `feffermanDualEquiv` (§3.4) with the predictable sign `K` of `A` and Hahn–Banach (`exists_dual_vector`).

*Needs:* §3.1, §3.2, §3.4, §4.1, §4.2; GeneralTheoryOfProcesses §1.12, §4.1, §4.3, §4.5, §4.7; SemimartingaleIntegration §3.2, §5.3, §6.4, §8.2; Mathlib `StrongDual`, `ContinuousLinearMap`, `exists_dual_vector`; Tau Ceti `TauCeti.Analysis.Normed.Module.RademacherSum.Kahane`.

**Checks.**

- Three elementary-integral boundedness criteria on adapted càdlàg `X`: boundedness of `{(V ● X)_t : |V| ≤ 1}` in probability at each `t` characterizes semimartingales (Bichteler–Dellacherie, SemimartingaleIntegration §6.4); upper boundedness of signed `E[(V ● X)_t]` characterizes quasimartingales (GeneralTheoryOfProcesses §2.4); uniform boundedness of `E[|V_0 X_0 + (V ● X)_t|]` over `|V| ≤ 1` and `t ≥ 0` characterizes `X ∈ ℋ¹`.
- For constant `X_t ≡ ξ ∈ L¹(𝓕_0)`, choosing `H_0 = sgn(ξ)` gives `yorEmeryENorm X = E[|ξ|] = ‖X‖_{ℋ¹}`; omitting `H_0 X_0` would annihilate all constant processes.
- On a one-point space `Ω = {*}`, `H¹ = BMO = {0}` and `ℋ¹` is the space of right-continuous finite-variation functions on `[0, ∞)` normed by `|X_0| + Var(X)_∞`, whose dual strictly exceeds bounded Borel functions `K` (e.g. `A ↦ ∑_{t > 0} ΔA_t`), explaining why `(ℋ¹)* ≃ BMO × (𝒜¹_pred)*` rather than `BMO × L^∞_pred`.

## Downstream consumers

- [StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md) and semimartingale-driven SDEs `dX = F(X_-) dZ`: consume the jump BDG inequalities (`bdg_upper`, `bdg_lower`, `bdg_predQuadVariation_equiv_of_two_le`, §2.3), the `ℋᵖ` Banach spaces (§4.1), and Émery's stochastic-integral inequalities (`emery_inequality_bdd`, `emery_inequality_holder`, §4.2) for `Lᵖ` moment bounds and Picard contractions.
- Weighted martingale inequalities and Girsanov change-of-measure theory for jump semimartingales: consume the `BMO`–reverse Hölder `(R_p)`–Muckenhoupt `(A_q)` characterizations, Gehring self-improvement (§3.3), and John–Nirenberg exponential bounds (§1.3, §3.2) to verify uniform integrability of Doléans-Dade densities.
- Quadratic backward stochastic differential equations (BSDEs) with jumps and utility indifference pricing: consume `MartingaleBMO` (§3.2), Fefferman duality (`feffermanDualEquiv`, §3.4), and `emery_bmo_multiplier_inequality` (§4.2).

## Scope and ownership

This roadmap owns the continuous-time (`ℝ≥0`) real-valued theory of optional dual projections, potential-energy and compensator inequalities, the Davis decomposition, jump BDG and predictable-bracket inequalities (`1 ≤ p < ∞`), the martingale spaces `Hᵖ` (`1 ≤ p < ∞`) and `BMO` (John–Nirenberg, reverse Hölder / Muckenhoupt links, Fefferman duality), and the semimartingale spaces `ℋᵖ` (`1 ≤ p ≤ ∞`) with Émery and Yor–Émery / `ℋ¹`–`BMO` duality (Dellacherie–Meyer Part B, Ch. VI §§2–3 nos. 73–75, 89–113; Ch. VII §3 nos. 64–105).

Boundaries with neighboring roadmaps:

- [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) owns optional and predictable σ-algebras, section theorems, predictable times, simple processes, jump exhaustion, Doob–Meyer decompositions, optional and predictable projections, Stieltjes integrals, predictable compensators (`Aᵖ`), and the fundamental decomposition of local martingales. This roadmap consumes them and adds the complementary optional dual projection `Aᵒ` and potential-energy theory.
- [SemimartingaleIntegration](../SemimartingaleIntegration/README.md) owns `AEEqProcess`, `ℳ²`, `⟨M⟩`, semimartingales, special semimartingales, `stoppedProcessBefore`, Lenglart's inequality, the Émery topology, stochastic integration on `L(X)`, Bichteler–Dellacherie, quadratic variation `[X]`, covariation `[X, Y]`, and Itô's formula. This roadmap builds `Hᵖ`, `BMO`, BDG, and `ℋᵖ` norm and duality theory on top of them.
- [StochasticCalculus](../StochasticCalculus/README.md) owns Brownian motion, continuous local martingales, continuous-path Burkholder–Davis–Gundy inequalities (§4.3, including `0 < p < 1`), continuous stochastic exponentials and finite-horizon Novikov/Kazamaki criteria (§5.4), and diffusions. This roadmap treats general càdlàg local martingales with jumps for `1 ≤ p < ∞` and does not restate continuous-only BDG or construct `ℰ(X)`.
- [BanachValuedMartingales](../BanachValuedMartingales/README.md) owns discrete-time (`ℤ`) Banach-valued martingales, discrete Gundy/Davis decompositions, operator-valued transforms, martingale type/cotype, and discrete/Euclidean-cube John–Nirenberg. This roadmap treats continuous-time (`ℝ≥0`) real-valued càdlàg martingales and semimartingales.
- Construction of the general jump Doléans-Dade stochastic exponential `ℰ(X)` and semimartingale characteristics `(B, C, ν)` lies outside this roadmap; §3.3 interacts with stochastic exponentials solely through the linear stochastic integral equation predicate `IsStochasticExponential`.

## Exact supplier contracts

The [Lake manifest](../../lake-manifest.json) pins the Mathlib and Tau Ceti revisions imported by [Suggested.lean](Suggested.lean).

### From Mathlib

- Filtrations, stopping times, stopped processes, and localization: `MeasureTheory.Filtration`, `Filtration.IsRightContinuous`, `Filtration.IsComplete`, `Filtration.predictable`, `Filtration.limitProcess`, `MeasureTheory.IsStoppingTime`, `IsStoppingTime.measurableSpace`, `MeasureTheory.stoppedProcess`, `MeasureTheory.stoppedValue`, `ProbabilityTheory.Locally`, `ProbabilityTheory.IsLocalizingSequence`, `ProbabilityTheory.Indistinguishable`.
- Processes, paths, and martingales: `MeasureTheory.StronglyAdapted`, `MeasureTheory.IsStronglyPredictable`, `MeasureTheory.Martingale`, `MeasureTheory.Supermartingale`, `MeasureTheory.UniformIntegrable`, `IsCadlag`, `IsRightContinuous`, `LocallyBoundedVariationOn`, `eVariationOn`.
- Measure theory, conditional expectations, and `Lᵖ` spaces: `MeasureTheory.condExp`, `MeasureTheory.condLExp`, `MeasureTheory.lintegral`, `MeasureTheory.lintegral_prod`, `MeasureTheory.eLpNorm`, `MeasureTheory.Measure.trim`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Real.exp`, `Real.log`, `Real.Gamma`, `Nat.factorial`.
- Normed spaces and duality: `Submodule`, `NormedSpace.Core`, `NormedAddCommGroup.ofCore`, `NormedSpace.ofCore`, `CompleteSpace`, `StrongDual`, `ContinuousLinearMap`, `LinearMap.mkContinuous`, `ContinuousLinearEquiv`, `LinearIsometryEquiv`, `InnerProductSpace.toDual`, `exists_dual_vector`, `Dense`.

### From Tau Ceti

- Optional σ-algebra: `TauCeti.Probability.Process.Filtration.Optional` (`MeasureTheory.Filtration.optional`, `MeasureTheory.Filtration.predictable_le_optional`).
- Class D: `TauCeti.Probability.Martingale.ClassD` (`TauCeti.IsClassD`).
- `Lᵖ` duality: `TauCeti.MeasureTheory.Function.Lp.Duality` (`MeasureTheory.Lp.toDual`) and `TauCeti.MeasureTheory.Function.Lp.Dual` (`MeasureTheory.Lp.dualEquiv`).
- Rademacher–Khintchine moment comparison: `TauCeti.Analysis.Normed.Module.RademacherSum.Kahane` (`TauCeti.rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment`).

### From GeneralTheoryOfProcesses

- Layer 0: jumps `Function.jump` (`Δ`) and uniform càdlàg limits (`isCadlag_of_tendstoUniformlyOn_Iic`, §0.2), Stieltjes measures `stieltjesMeasureOfMono` (§0.3).
- Layer 1: `Filtration.stoppedValue'` (§1.1), `leftLimProcess` (§1.2), optional σ-algebra (§1.4), predictable times and announcing sequences (§1.5, §1.9), début theorem (§1.7), optional section theorem (§1.8), jump exhaustion (§1.11), and `SimpleProcess` with elementary integral `V ● X` (§1.12).
- Layer 2: Doob's `Lᵖ` inequality (§2.1), terminal limits and optional sampling at infinity (§2.3), `cadlagModifReal` (§2.4), localization (§2.5), `IsLocalMartingale`, `IsSquareIntegrable`, `IsLocallySquareIntegrable` (§2.6), and class D (§2.7).
- Layer 3: `doleansMeasureOfMono` and Doob–Meyer decompositions (§3.3, §3.4).
- Layer 4: `stieltjesMeasureIic` and `stieltjesIntegral` (§4.1), `HasFiniteVariation`, `HasIntegrableVariation`, `HasLocallyIntegrableVariation`, `variationProcess`, `posVariationProcess`, `negVariationProcess` (§4.2), `stieltjesIntegralProcess` (§4.3), `IsOptionalProjection` and predictable projections (§4.4), `jumpAt` and martingales at predictable times (§4.5), `IsPredictableCompensator` and `compensator` (§4.6), predictable signs (§4.7), jumps of compensators (§4.8), and local-martingale jump decomposition (§4.9).

### From SemimartingaleIntegration

- Layer 2: `AEStronglyAdapted`, `AEEqProcess` (`Ω →ₚ[P, 𝓕] ℝ`), `SquareIntegrable` (`ℳ²`, §2.1), and `predQuadVariation` (`⟨M⟩`, §2.2).
- Layer 3: `IsSemimartingaleDecomposition`, `IsSemimartingale` (§3.1), `IsSpecialSemimartingale` (§3.2), and `stoppedProcessBefore` (§3.3).
- Layer 4: `leftValue` (§4.1) and Lenglart's inequality (§4.5).
- Layer 5: `IsSemimartIntegrable` and `semimartIntegral` (`H ●[𝓕, P] X`, §§5.3–5.4).
- Layer 6: Bichteler–Dellacherie theorem `isSemimartingale_iff_isGoodIntegrator` (§6.4).
- Layer 8: `semimartQuadVariation`, `semimartCovariation`, Kunita–Watanabe, partition limits (§8.2), `[M] - ⟨M⟩` martingale property (§8.3), and brackets of stochastic integrals (§8.5).
- Layer 9: Itô's formula for real semimartingales (§9.1).

## References

- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, B (Chapters V–VIII), North-Holland, 1982: Ch. VI, §2, nos. 73–75 (pp. 142–147, optional dual projections); Ch. VI, §3, nos. 89–113 (pp. 166–198, potentials, Meyer energy, Garsia–Neveu, and John–Nirenberg for bounded potentials); Ch. VII, §3, nos. 64–89 (pp. 274–303, `BMO`, John–Nirenberg, exponential integrability, `Hᵖ`, Fefferman inequality and duality); Ch. VII, §3, nos. 90–92 (pp. 304–308, continuous-time Davis decomposition and Burkholder–Davis–Gundy inequalities); Ch. VII, §3, nos. 98–105 (pp. 312–321, semimartingale spaces `ℋᵖ`, Émery inequalities, prelocal `ℋ^∞`, and Yor–Émery / `ℋ¹`–`BMO` duality).
- B. Davis, On the integrability of the martingale square function, *Israel Journal of Mathematics* 8, 1970, pp. 187–190.
- D. L. Burkholder, Distribution function inequalities for martingales, *Annals of Probability* 1, 1973, pp. 19–42.
- A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973, Ch. III–IV.
- P.-A. Meyer, Un cours sur les intégrales stochastiques, *Séminaire de Probabilités X*, Lecture Notes in Mathematics 511, Springer, 1976, pp. 245–400 (Ch. V–VI, `H¹`, `BMO`, Fefferman duality, and BDG).
- M. Émery, Stabilité des solutions des équations différentielles stochastiques: application aux intégrales multiplicatives stochastiques, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 41, 1978, pp. 241–262; and Une topologie sur l'espace des semimartingales, *Séminaire de Probabilités XIII*, Lecture Notes in Mathematics 721, Springer, 1979, pp. 260–280.
- M. Yor, Sous-espaces denses dans L¹ ou H¹ et représentation des martingales, *Séminaire de Probabilités XII*, Lecture Notes in Mathematics 649, Springer, 1978, §1 (pp. 265–275).
- C. Doléans-Dade and P.-A. Meyer, Inégalités de normes avec poids, *Séminaire de Probabilités XIII*, Lecture Notes in Mathematics 721, Springer, 1979, pp. 313–331.
- E. Lenglart, D. Lépingle, and M. Pratelli, Présentation unifiée de certaines inégalités de la théorie des martingales, *Séminaire de Probabilités XIV*, Lecture Notes in Mathematics 784, Springer, 1980, §§3–4 (pp. 26–48).
- S. He, J. Wang, and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC Press, 1992, Ch. V (§3, dual projections) and Ch. X (§§1–4, `Hᵖ`, `BMO`, Fefferman, BDG, and `ℋᵖ`).
- N. Kazamaki, *Continuous Exponential Martingales and BMO*, Lecture Notes in Mathematics 1579, Springer, 1994, Ch. 2–3.
- P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer, 2005, Ch. IV (§4, BDG and `Hᵖ`) and Ch. V (§2, `ℋᵖ` semimartingale spaces and Émery's inequalities).
