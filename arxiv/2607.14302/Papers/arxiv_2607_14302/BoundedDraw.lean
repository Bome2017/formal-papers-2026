module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_14302.UniformState

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Bounded Uniform Draw with Residual Uniform State (Algorithm 1 & Proposition 2)

Formalization of Algorithm 1 (`\label{alg:range}`) and Proposition 2 (`\label{prop:draw-contract}`)
from Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler"*
(`arXiv:2607.14302v1`), under standard Lean axioms. The realized branch-state entropy loss bound
of Section 2.2 Equation (11) (`\label{eq:range-loss-bound}`) is proved in
`Papers.arxiv_2607_14302.BranchLoss`.

## Main declarations

* `Papers.arxiv_2607_14302.unifDigitMeasure`, `Papers.arxiv_2607_14302.streamMeasure`,
  `Papers.arxiv_2607_14302.IsUniformDigitStream`,
  `Papers.arxiv_2607_14302.streamMeasure_prefix_inter_shift`: radix-$A$ source-digit stream law
  and prefix-shift factorization.
* `Papers.arxiv_2607_14302.expandSteps`, `Papers.arxiv_2607_14302.expandLoop`,
  `Papers.arxiv_2607_14302.drawAttempt`, `Papers.arxiv_2607_14302.drawLoopState`,
  `Papers.arxiv_2607_14302.drawTerminates`, `Papers.arxiv_2607_14302.drawStopStep`,
  `Papers.arxiv_2607_14302.drawOutput`, `Papers.arxiv_2607_14302.boundedDrawX`,
  `Papers.arxiv_2607_14302.boundedDrawZ`, `Papers.arxiv_2607_14302.boundedDrawM`,
  `Papers.arxiv_2607_14302.boundedDrawStream`: Algorithm 1 operational formalization.
* `Papers.arxiv_2607_14302.boundedDraw_contract`,
  `Papers.arxiv_2607_14302.boundedDraw_contract_paper`: composable and verbatim Proposition 2.
* `Papers.arxiv_2607_14302.canonSamplerMeasure`: canonical product probability space
  $\mathrm{Fin}\, M_0 \times (\mathbb{N} \to \mathbb{N})$ for non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2607_14302

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Source-digit stream and prefix-shift factorization -/

/-- Uniform probability distribution on the digit alphabet $[A] = \{0, \ldots, A - 1\}$. -/
noncomputable def unifDigitMeasure (A : ℕ) : Measure ℕ :=
  ProbabilityTheory.uniformOn (Finset.range A : Set ℕ)
/-- Definitional equation for `unifDigitMeasure`. -/
theorem unifDigitMeasure_def (A : ℕ) :
    unifDigitMeasure A = ProbabilityTheory.uniformOn (Finset.range A : Set ℕ) := by rfl
/-- For any positive radix $A > 0$, `unifDigitMeasure A` is a probability measure. -/
theorem isProbabilityMeasure_unifDigitMeasure {A : ℕ} (hA : 0 < A) :
    IsProbabilityMeasure (unifDigitMeasure A) :=
  unifDigitMeasure_def A ▸ ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (Finset.nonempty_range_iff.mpr hA.ne'))
/-- Singleton mass of `unifDigitMeasure A` for any digit $d < A$. -/
theorem unifDigitMeasure_singleton {A d : ℕ} (hd : d < A) :
    unifDigitMeasure A {d} = 1 / (A : ENNReal) := by
  rw [unifDigitMeasure_def, show ({d} : Set ℕ) = (↑({d} : Finset ℕ) : Set ℕ) by simp,
    ProbabilityTheory.uniformOn_apply_finset, Finset.card_range]; simp [hd]

/-- Infinite product measure of i.i.d. uniform digits on $[A]$. -/
noncomputable def streamMeasure (A : ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unifDigitMeasure A)
/-- Definitional equation for `streamMeasure`. -/
theorem streamMeasure_def (A : ℕ) :
    streamMeasure A = Measure.infinitePi (fun _ : ℕ ↦ unifDigitMeasure A) := by rfl
/-- For any positive radix $A > 0$, `streamMeasure A` is a probability measure. -/
theorem isProbabilityMeasure_streamMeasure {A : ℕ} (hA : 0 < A) :
    IsProbabilityMeasure (streamMeasure A) := by
  have : IsProbabilityMeasure (unifDigitMeasure A) := isProbabilityMeasure_unifDigitMeasure hA
  rw [streamMeasure_def]; infer_instance

/-- Random sequence $U : \Omega \to (\mathbb{N} \to \mathbb{N})$ of i.i.d. uniform digits on
$[A]$. -/
def IsUniformDigitStream {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ) (U : Ω → ℕ → ℕ) : Prop :=
  iIndepFun (fun i ω ↦ U ω i) μ ∧ ∀ i : ℕ, IsUniformState μ (fun ω ↦ U ω i) (fun _ ↦ A)
/-- Definitional equation for `IsUniformDigitStream`. -/
theorem isUniformDigitStream_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ) (U : Ω → ℕ → ℕ) :
    IsUniformDigitStream μ A U = (iIndepFun (fun i ω ↦ U ω i) μ ∧
      ∀ i : ℕ, IsUniformState μ (fun ω ↦ U ω i) (fun _ ↦ A)) := by rfl
/-- Characterization of `IsUniformDigitStream`. -/
@[simp, grind =]
theorem isUniformDigitStream_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ) (U : Ω → ℕ → ℕ) :
    IsUniformDigitStream μ A U ↔ iIndepFun (fun i ω ↦ U ω i) μ ∧
      ∀ i : ℕ, IsUniformState μ (fun ω ↦ U ω i) (fun _ ↦ A) := by rfl

/-- Pushforward of `streamMeasure A` onto coordinate $i$ is `unifDigitMeasure A`. -/
theorem streamMeasure_map_eval {A : ℕ} (hA : 0 < A) (i : ℕ) :
    (streamMeasure A).map (Function.eval i) = unifDigitMeasure A := by
  have : IsProbabilityMeasure (unifDigitMeasure A) := isProbabilityMeasure_unifDigitMeasure hA
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs, streamMeasure_def,
    show (Function.eval i : (ℕ → ℕ) → ℕ) ⁻¹' s = Set.pi (↑({i} : Finset ℕ) : Set ℕ) (fun _ ↦ s) by
      ext u; simp,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ unifDigitMeasure A) (fun _ _ ↦ hs)]; simp

/-- The law of a measurable uniform source-digit stream is `streamMeasure A`. -/
theorem IsUniformDigitStream.map_eq_streamMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ} {U : Ω → ℕ → ℕ}
    (hA : 0 < A) (hU_meas : Measurable U) (hU : IsUniformDigitStream μ A U) :
    μ.map U = streamMeasure A := by
  have hc : ∀ i, Measurable (fun ω ↦ U ω i) := fun i ↦ (measurable_pi_apply i).comp hU_meas
  rw [show U = (fun ω i ↦ U ω i) from rfl, hU.1.map_fun_eq_infinitePi_map hc, streamMeasure_def]
  congr 1; funext i; rw [unifDigitMeasure_def]; exact (hU.2 i).map_eq_uniformOn (hc i) hA

/-- Conversely, a measurable sequence with law `streamMeasure A` is a uniform digit stream. -/
theorem isUniformDigitStream_of_map_eq_streamMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ} {U : Ω → ℕ → ℕ}
    (hA : 0 < A) (hU_meas : Measurable U) (hmap : μ.map U = streamMeasure A) :
    IsUniformDigitStream μ A U := by
  have hc : ∀ i, Measurable (fun ω ↦ U ω i) := fun i ↦ (measurable_pi_apply i).comp hU_meas
  have hm : ∀ i, μ.map (fun ω ↦ U ω i) = unifDigitMeasure A := fun i ↦ by
    change μ.map ((Function.eval i) ∘ U) = unifDigitMeasure A
    rw [← Measure.map_map (measurable_pi_apply i) hU_meas, hmap, streamMeasure_map_eval hA i]
  refine ⟨?_, fun i ↦ (isUniformState_const_iff_map_eq_uniformOn μ (hc i) hA).mpr (hm i)⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hc]; simpa [streamMeasure_def, hm] using hmap

/-- Almost every sequence under `streamMeasure A` has all digits strictly below $A$. -/
theorem ae_lt_streamMeasure {A : ℕ} (hA : 0 < A) :
    ∀ᵐ u ∂(streamMeasure A), ∀ i : ℕ, u i < A := by
  rw [ae_all_iff]; intro i; rw [ae_iff,
    show {u : ℕ → ℕ | ¬ u i < A} = (Function.eval i : (ℕ → ℕ) → ℕ) ⁻¹' (Finset.range A : Set ℕ)ᶜ by
      ext u; simp,
    ← Measure.map_apply (measurable_pi_apply i) (Finset.measurableSet _).compl,
    streamMeasure_map_eval hA i, unifDigitMeasure_def,
    ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet _)]
  exact Set.inter_compl_self _

/-- Shift a digit stream forward by $c$ positions, discarding the first $c$ digits. -/
def shiftStream (c : ℕ) (u : ℕ → ℕ) : ℕ → ℕ := fun i ↦ u (c + i)
/-- Definitional equation for `shiftStream`. -/
theorem shiftStream_def (c : ℕ) (u : ℕ → ℕ) : shiftStream c u = fun i ↦ u (c + i) := by rfl
/-- Coordinate evaluation of `shiftStream`. -/
@[simp, grind =]
theorem shiftStream_apply (c : ℕ) (u : ℕ → ℕ) (i : ℕ) : shiftStream c u i = u (c + i) := by rfl
/-- Shifting by $0$ is the identity on streams. -/
@[simp, grind =]
theorem shiftStream_zero (u : ℕ → ℕ) : shiftStream 0 u = u := by ext i; simp [shiftStream_apply]
/-- Composition of two stream shifts adds the offsets. -/
theorem shiftStream_shiftStream (c₁ c₂ : ℕ) (u : ℕ → ℕ) :
    shiftStream c₁ (shiftStream c₂ u) = shiftStream (c₂ + c₁) u := by
  ext i; simp [shiftStream_apply, add_assoc]
/-- Shifting a stream by a fixed offset is measurable. -/
theorem measurable_shiftStream (c : ℕ) : Measurable (shiftStream c) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (c + i)

/-- Append the first $c$ digits of a stream $u$ in radix $A$ to an initial state $Z$. -/
def appendDigits (A Z : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => Z
  | c + 1 => A * appendDigits A Z u c + u c
/-- Appending $0$ digits leaves $Z$ unchanged. -/
@[simp, grind =]
theorem appendDigits_zero (A Z : ℕ) (u : ℕ → ℕ) : appendDigits A Z u 0 = Z := by rfl
/-- Recursive step for `appendDigits`. -/
@[simp, grind =]
theorem appendDigits_succ (A Z : ℕ) (u : ℕ → ℕ) (c : ℕ) :
    appendDigits A Z u (c + 1) = A * appendDigits A Z u c + u c := by rfl
/-- Unfolding `appendDigits` from the front digit $u(0)$ and shifted stream. -/
theorem appendDigits_succ_front (A Z : ℕ) (u : ℕ → ℕ) (c : ℕ) :
    appendDigits A Z u (c + 1) = appendDigits A (A * Z + u 0) (shiftStream 1 u) c := by
  induction c with
  | zero => simp
  | succ k ih => rw [appendDigits_succ, ih, appendDigits_succ, shiftStream_apply, add_comm 1 k]
/-- Range bound for `appendDigits`: if $Z < M$ and $u_i < A$ for $i < c$, then
`appendDigits A Z u c < A ^ c * M`. -/
theorem appendDigits_lt {A Z M c : ℕ} {u : ℕ → ℕ}
    (hZ : Z < M) (hu : ∀ i : Fin c, u i < A) : appendDigits A Z u c < A ^ c * M := by
  induction c with
  | zero => simpa using hZ
  | succ k ih =>
    rw [appendDigits_succ, pow_succ', mul_assoc]
    have h1 := Nat.mul_le_mul_left A (ih fun i ↦ hu ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have h2 : u k < A := hu ⟨k, Nat.lt_succ_self k⟩
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at h1; omega

/-- Radix bijection characterization of `appendDigits`: for $A > 0$ and $w < A^c M$, there exist
unique $z_0 < M$ and $d_0 : \mathrm{Fin}\, c \to [A]$ yielding $w$. -/
theorem exists_unique_digits_of_lt {A M c w : ℕ} (hA : 0 < A) (hw : w < A ^ c * M) :
    ∃ (z₀ : ℕ) (d₀ : Fin c → ℕ), z₀ < M ∧ (∀ i, d₀ i < A) ∧
      ∀ (z : ℕ) (u : ℕ → ℕ), (z < M ∧ (∀ i : Fin c, u i < A) ∧ appendDigits A z u c = w) ↔
        (z = z₀ ∧ ∀ i : Fin c, u i = d₀ i) := by
  induction c generalizing w with
  | zero => exact ⟨w, Fin.elim0, by simpa using hw, fun i ↦ Fin.elim0 i, fun z u ↦
      ⟨fun ⟨_, _, h⟩ ↦ ⟨h, fun i ↦ Fin.elim0 i⟩,
       fun ⟨h, _⟩ ↦ ⟨by simpa [h] using hw, fun i ↦ Fin.elim0 i, h⟩⟩⟩
  | succ k ih =>
    obtain ⟨z₀, d₀', hz₀, hd₀', hiff⟩ := ih ((Nat.div_lt_iff_lt_mul hA).mpr
      (by simpa [pow_succ', mul_assoc, mul_comm A] using hw))
    let d₀ : Fin (k + 1) → ℕ := fun i ↦ if h : i.1 < k then d₀' ⟨i.1, h⟩ else w % A
    have hd₀ : ∀ i : Fin (k + 1), d₀ i < A := fun i ↦ by
      dsimp only [d₀]
      split_ifs with hi
      · exact hd₀' ⟨i.1, hi⟩
      · exact Nat.mod_lt w hA
    refine ⟨z₀, d₀, hz₀, hd₀, fun z u ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨hz, hu, heq⟩; rw [appendDigits_succ] at heq
      have huk := hu ⟨k, Nat.lt_succ_self k⟩
      have hdiv : appendDigits A z u k = w / A := by
        rw [← heq, Nat.mul_add_div hA, Nat.div_eq_of_lt huk, add_zero]
      have hmod : u k = w % A := by rw [← heq, Nat.mul_add_mod, Nat.mod_eq_of_lt huk]
      have hp := (hiff z u).mp ⟨hz, fun i ↦ hu ⟨i.1, Nat.lt_succ_of_lt i.2⟩, hdiv⟩
      exact ⟨hp.1, fun i ↦ by
        dsimp only [d₀]; split_ifs with hi
        · exact hp.2 ⟨i.1, hi⟩
        · simpa [show i.1 = k by omega] using hmod⟩
    · rintro ⟨rfl, hu⟩
      have hp := (hiff z u).mpr
        ⟨rfl, fun i ↦ by simpa [d₀, i.2] using hu ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
      have huk : u k = w % A := by simpa [d₀] using hu ⟨k, Nat.lt_succ_self k⟩
      exact ⟨hp.1, fun i ↦ if hi : i.1 < k then hp.2.1 ⟨i.1, hi⟩ else by
        rw [show i.1 = k by omega, huk]; exact Nat.mod_lt w hA,
        by rw [appendDigits_succ, hp.2.2, huk, Nat.div_add_mod]⟩

/-- For fixed $A$ and $c$, `appendDigits A` is measurable in $(z, u)$. -/
theorem measurable_appendDigits (A c : ℕ) :
    Measurable (fun p : ℕ × (ℕ → ℕ) ↦ appendDigits A p.1 p.2 c) := by
  induction c with
  | zero => exact measurable_fst
  | succ k ih => exact (measurable_const.mul ih).add ((measurable_pi_apply k).comp measurable_snd)

/-- Product-split equivalence of `streamMeasure A` into its length-$c$ prefix and shifted tail. -/
theorem streamMeasure_map_split {A : ℕ} (hA : 0 < A) (c : ℕ) :
    (streamMeasure A).map (fun u ↦ (fun i : Fin c ↦ u i, shiftStream c u)) =
      (Measure.pi (fun _ : Fin c ↦ unifDigitMeasure A)).prod (streamMeasure A) := by
  have : IsProbabilityMeasure (unifDigitMeasure A) := isProbabilityMeasure_unifDigitMeasure hA
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hA
  let ν₁ : Measure (Fin c → ℕ) := Measure.pi (fun _ : Fin c ↦ unifDigitMeasure A)
  let ν₂ : Measure (ℕ → ℕ) := streamMeasure A
  let Φ : (ℕ → ℕ) → (Fin c → ℕ) × (ℕ → ℕ) := fun u ↦ (fun i : Fin c ↦ u i, shiftStream c u)
  let Ψ : (Fin c → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) :=
    fun p n ↦ if h : n < c then p.1 ⟨n, h⟩ else p.2 (n - c)
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun i : Fin c ↦ measurable_pi_apply i.1).prodMk (measurable_shiftStream c)
  have hΨ : Measurable Ψ := Measurable.of_eval fun n ↦ by
    by_cases hn : n < c <;> simp only [Ψ, hn, ↓reduceDIte]
    · exact (measurable_pi_apply (⟨n, hn⟩ : Fin c)).comp measurable_fst
    · exact (measurable_pi_apply (n - c)).comp measurable_snd
  have hΦΨ : Φ ∘ Ψ = id := funext fun ⟨p, v⟩ ↦ Prod.ext (funext fun i ↦ by simp [Φ, Ψ])
    (funext fun i ↦ by simp [Φ, Ψ, shiftStream_apply, show ¬ c + i < c by omega])
  have hmapΨ : (ν₁.prod ν₂).map Ψ = streamMeasure A := by
    rw [streamMeasure_def]
    refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ unifDigitMeasure A) fun s t ht ↦ ?_
    rw [Measure.map_apply hΨ (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let s₁ := s.filter (· < c); let s₂ := (s.filter (c ≤ ·)).image (· - c)
    let S₁ : Set (Fin c → ℕ) := Set.univ.pi fun i : Fin c ↦ if (i : ℕ) ∈ s then t i else univ
    let S₂ : Set (ℕ → ℕ) := Set.pi s₂ fun k ↦ t (c + k)
    have hpre : Ψ ⁻¹' Set.pi s t = S₁ ×ˢ S₂ := by
      ext ⟨p, v⟩
      simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, S₁, S₂, mem_univ, true_implies]
      refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ n hns ↦ ?_⟩
      · split_ifs with hi; exacts [by simpa [Ψ, i.2] using h i.1 hi, trivial]
      · rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
        simpa [Ψ, show ¬ n < c by omega, show c + (n - c) = n by omega] using h n h1
      · dsimp only [Ψ]; split_ifs with hn
        · simpa [hns] using h1 ⟨n, hn⟩
        · simpa [show c + (n - c) = n by omega] using
            h2 (n - c) (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hns, by omega⟩, rfl⟩)
    rw [hpre, Measure.prod_prod]
    have hν₁ : ν₁ S₁ = ∏ n ∈ s₁, unifDigitMeasure A (t n) := by
      rw [show ν₁ = Measure.pi (fun _ : Fin c ↦ unifDigitMeasure A) from rfl, Measure.pi_pi,
        show (∏ i : Fin c, unifDigitMeasure A (if (i : ℕ) ∈ s then t i else univ)) =
          ∏ i : Fin c, if (i : ℕ) ∈ s then unifDigitMeasure A (t i) else 1 by
            congr 1; ext i; split_ifs <;> simp,
        Finset.prod_ite, Finset.prod_const_one, mul_one]
      exact Finset.prod_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hn
          ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hν₂ : ν₂ S₂ = ∏ n ∈ s.filter (c ≤ ·), unifDigitMeasure A (t n) := by
      rw [show ν₂ = Measure.infinitePi (fun _ : ℕ ↦ unifDigitMeasure A) from rfl,
        Measure.infinitePi_pi (μ := fun _ : ℕ ↦ unifDigitMeasure A) (fun k _ ↦ ht (c + k))]
      refine Finset.prod_bij (fun k _ ↦ c + k) (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨by simpa [show c + (n - c) = n by omega] using h1, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun n hn ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hn
          ⟨n - c, Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨h1, h2⟩, rfl⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hν₁, hν₂, ← show s.filter (fun n ↦ ¬ n < c) = s.filter (c ≤ ·) by ext n; simp [not_lt]]
    exact Finset.prod_filter_mul_prod_filter_not s (· < c) (fun n ↦ unifDigitMeasure A (t n))
  conv_lhs => rw [← hmapΨ]
  rw [Measure.map_map hΦ hΨ, hΦΨ, Measure.map_id]

/-- Stream-split factorization: fixing the first $c$ digits to $d : \mathrm{Fin}\, c \to [A]$ and
requiring the shifted tail in $F$ has measure $A^{-c} \cdot \mathrm{streamMeasure}\, A\, F$. -/
theorem streamMeasure_prefix_inter_shift {A : ℕ} (hA : 0 < A) (c : ℕ)
    (d : Fin c → ℕ) (hd : ∀ i, d i < A) {F : Set (ℕ → ℕ)} (hF : MeasurableSet F) :
    streamMeasure A {u | (∀ i : Fin c, u i = d i) ∧ shiftStream c u ∈ F} =
      (1 / (A : ENNReal) ^ c) * streamMeasure A F := by
  have : IsProbabilityMeasure (unifDigitMeasure A) := isProbabilityMeasure_unifDigitMeasure hA
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hA
  let Φ : (ℕ → ℕ) → (Fin c → ℕ) × (ℕ → ℕ) := fun u ↦ (fun i : Fin c ↦ u i, shiftStream c u)
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun i : Fin c ↦ measurable_pi_apply i.1).prodMk (measurable_shiftStream c)
  rw [show {u : ℕ → ℕ | (∀ i : Fin c, u i = d i) ∧ shiftStream c u ∈ F} = Φ ⁻¹' ({d} ×ˢ F) by
      ext u; simp [Φ, funext_iff],
    ← Measure.map_apply hΦ ((measurableSet_singleton d).prod hF), streamMeasure_map_split hA c,
    Measure.prod_prod, show ({d} : Set (Fin c → ℕ)) = Set.univ.pi fun i ↦ {d i} by
      ext p; simp [funext_iff], Measure.pi_pi]
  congr 1; simp [fun i ↦ unifDigitMeasure_singleton (hd i), one_div, ENNReal.inv_pow]

/-! ### Operational formalization of Algorithm 1 -/

/-- Number of digit appends in the inner expansion `while` loop of Algorithm 1 from modulus $M$. -/
def expandSteps (A N R M : ℕ) : ℕ :=
  if h : 2 ≤ A ∧ 0 < N ∧ 0 < M then
    Nat.find (exists_pow_mul_mod_mul_lt (R := R) h.2.1 h.1 h.2.2)
  else 0
/-- Post-condition of `expandSteps`: $(M_w \bmod N) R < M_w$ for $M_w = A^c M$. -/
theorem expandSteps_spec {A N R M : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hM : 0 < M) :
    ((A ^ expandSteps A N R M * M) % N) * R < A ^ expandSteps A N R M * M := by
  have h : 2 ≤ A ∧ 0 < N ∧ 0 < M := ⟨hA, hN, hM⟩
  simp only [expandSteps, h, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_pow_mul_mod_mul_lt (R := R) hN hA hM)
/-- Minimality of `expandSteps`: for $k < \mathrm{expandSteps}\, A\, N\, R\, M$, the guard holds. -/
theorem expandSteps_min {A N R M : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hM : 0 < M)
    {k : ℕ} (hk : k < expandSteps A N R M) : A ^ k * M ≤ ((A ^ k * M) % N) * R := by
  have h : 2 ≤ A ∧ 0 < N ∧ 0 < M := ⟨hA, hN, hM⟩
  simp only [expandSteps, h, and_self, ↓reduceDIte] at hk
  exact not_lt.mp (Nat.find_min (exists_pow_mul_mod_mul_lt (R := R) hN hA hM) hk)
/-- When the while-loop guard already fails, `expandSteps` is $0$. -/
theorem expandSteps_eq_zero_of_lt {A N R M : ℕ} (hlt : (M % N) * R < M) :
    expandSteps A N R M = 0 := by
  by_cases h : 2 ≤ A ∧ 0 < N ∧ 0 < M
  · simp only [expandSteps, h, and_self, ↓reduceDIte]
    exact Nat.le_zero.mp (Nat.find_min' _ (by simpa using hlt))
  · simp [expandSteps, h]
/-- Recursive step of `expandSteps` when the while-loop guard holds. -/
theorem expandSteps_eq_succ_of_le {A N R M : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hM : 0 < M) (hle : M ≤ (M % N) * R) :
    expandSteps A N R M = expandSteps A N R (A * M) + 1 := by
  have hAM : 0 < A * M := Nat.mul_pos (by omega) hM
  have hsp1 := expandSteps_spec (R := R) hA hN hM; have hsp2 := expandSteps_spec (R := R) hA hN hAM
  set k₁ := expandSteps A N R M; set k₂ := expandSteps A N R (A * M)
  have hpos : 0 < k₁ := by
    by_contra h0; rw [show k₁ = 0 by omega, pow_zero, one_mul] at hsp1; omega
  have hle1 : k₁ ≤ k₂ + 1 := by
    change (if h : 2 ≤ A ∧ 0 < N ∧ 0 < M then _ else 0) ≤ k₂ + 1
    simp only [hA, hN, hM, and_self, ↓reduceDIte]
    exact Nat.find_min' _ (by simpa [pow_succ, mul_assoc] using hsp2)
  have hle2 : k₂ ≤ k₁ - 1 := by
    change (if h : 2 ≤ A ∧ 0 < N ∧ 0 < A * M then _ else 0) ≤ k₁ - 1
    simp only [hA, hN, hAM, and_self, ↓reduceDIte]
    exact Nat.find_min' _ (by
      simpa [show A ^ (k₁ - 1) * (A * M) = A ^ k₁ * M by
        conv_rhs => rw [show k₁ = (k₁ - 1) + 1 by omega, pow_succ, mul_assoc]] using hsp1)
  omega

/-- Inner expansion `while` loop of Algorithm 1 returning $(Z_w, M_w, u')$. -/
def expandLoop (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ × ℕ × (ℕ → ℕ) :=
  let c := expandSteps A N R M; (appendDigits A Z u c, A ^ c * M, shiftStream c u)
/-- Definitional equation for `expandLoop`. -/
theorem expandLoop_def (A N R Z M : ℕ) (u : ℕ → ℕ) :
    expandLoop A N R Z M u = (appendDigits A Z u (expandSteps A N R M),
      A ^ expandSteps A N R M * M, shiftStream (expandSteps A N R M) u) := by rfl
/-- When the expansion guard fails, `expandLoop` terminates without consuming digits. -/
theorem expandLoop_of_lt {A N R Z M : ℕ} {u : ℕ → ℕ} (hlt : (M % N) * R < M) :
    expandLoop A N R Z M u = (Z, M, u) := by simp [expandLoop_def, expandSteps_eq_zero_of_lt hlt]
/-- When the expansion guard holds, `expandLoop` unfolds by one digit-append iteration. -/
theorem expandLoop_of_le {A N R Z M : ℕ} {u : ℕ → ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hM : 0 < M) (hle : M ≤ (M % N) * R) :
    expandLoop A N R Z M u = expandLoop A N R (A * Z + u 0) (A * M) (shiftStream 1 u) := by
  rw [expandLoop_def, expandLoop_def, expandSteps_eq_succ_of_le hA hN hM hle]
  exact Prod.ext (appendDigits_succ_front A Z u _)
    (Prod.ext (by rw [pow_succ, mul_assoc]) (by rw [shiftStream_shiftStream, add_comm]))

/-- One outer-loop iteration of Algorithm 1: expands $(Z, M)$, splits $M_w = q N + s$, and accepts
(`Sum.inl`) or rejects (`Sum.inr`). -/
def drawAttempt (A N R Z M : ℕ) (u : ℕ → ℕ) :
    (ℕ × ℕ × ℕ × (ℕ → ℕ)) ⊕ (ℕ × ℕ × (ℕ → ℕ)) :=
  let w := expandLoop A N R Z M u; let q := w.2.1 / N
  if w.1 < q * N then Sum.inl (w.1 % N, w.1 / N, q, w.2.2)
  else Sum.inr (w.2.1 - 1 - w.1, w.2.1 - q * N, w.2.2)
/-- Definitional equation for `drawAttempt`. -/
theorem drawAttempt_def (A N R Z M : ℕ) (u : ℕ → ℕ) :
    drawAttempt A N R Z M u = let w := expandLoop A N R Z M u; let q := w.2.1 / N
      if w.1 < q * N then Sum.inl (w.1 % N, w.1 / N, q, w.2.2)
      else Sum.inr (w.2.1 - 1 - w.1, w.2.1 - q * N, w.2.2) := by rfl
private theorem drawAttempt_eq_inl {A N R Z M : ℕ} {u : ℕ → ℕ}
    (hacc : (expandLoop A N R Z M u).1 < ((expandLoop A N R Z M u).2.1 / N) * N) :
    drawAttempt A N R Z M u = Sum.inl ((expandLoop A N R Z M u).1 % N,
      (expandLoop A N R Z M u).1 / N, (expandLoop A N R Z M u).2.1 / N,
      (expandLoop A N R Z M u).2.2) := by
  rw [drawAttempt_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hacc).elim
private theorem drawAttempt_eq_inr {A N R Z M : ℕ} {u : ℕ → ℕ}
    (hrej : ¬ (expandLoop A N R Z M u).1 < ((expandLoop A N R Z M u).2.1 / N) * N) :
    drawAttempt A N R Z M u = Sum.inr ((expandLoop A N R Z M u).2.1 - 1 -
      (expandLoop A N R Z M u).1, (expandLoop A N R Z M u).2.1 - ((expandLoop A N R Z M u).2.1 / N)
      * N, (expandLoop A N R Z M u).2.2) := by
  rw [drawAttempt_def]; exact ite_eq_right_iff.mpr fun h ↦ (hrej h).elim

/-- State of Algorithm 1 after $h$ outer loop iterations. -/
def drawLoopState (A N R Z M : ℕ) (u : ℕ → ℕ) :
    ℕ → (ℕ × ℕ × ℕ × (ℕ → ℕ)) ⊕ (ℕ × ℕ × (ℕ → ℕ))
  | 0 => Sum.inr (Z, M, u)
  | h + 1 => match drawLoopState A N R Z M u h with
    | Sum.inl res => Sum.inl res
    | Sum.inr (Z_h, M_h, u_h) => drawAttempt A N R Z_h M_h u_h
/-- Initial state of `drawLoopState` at iteration $0$. -/
@[simp, grind =]
theorem drawLoopState_zero (A N R Z M : ℕ) (u : ℕ → ℕ) :
    drawLoopState A N R Z M u 0 = Sum.inr (Z, M, u) := by rfl
/-- Recursive transition of `drawLoopState`. -/
@[simp, grind =]
theorem drawLoopState_succ (A N R Z M : ℕ) (u : ℕ → ℕ) (h : ℕ) :
    drawLoopState A N R Z M u (h + 1) = match drawLoopState A N R Z M u h with
      | Sum.inl res => Sum.inl res
      | Sum.inr (Z_h, M_h, u_h) => drawAttempt A N R Z_h M_h u_h := by rfl
/-- Once `drawLoopState` reaches an accepted terminal state `Sum.inl res`, it remains frozen. -/
theorem drawLoopState_eq_inl_of_le {A N R Z M : ℕ} {u : ℕ → ℕ}
    {res : ℕ × ℕ × ℕ × (ℕ → ℕ)} {h k : ℕ}
    (hres : drawLoopState A N R Z M u h = Sum.inl res) (hk : h ≤ k) :
    drawLoopState A N R Z M u k = Sum.inl res := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => simpa using hres
  | succ d ih => rw [← Nat.add_assoc, drawLoopState_succ, ih]

/-- Predicate asserting that Algorithm 1 terminates in finitely many outer iterations. -/
def drawTerminates (A N R Z M : ℕ) (u : ℕ → ℕ) : Prop :=
  ∃ h : ℕ, (drawLoopState A N R Z M u h).isLeft
/-- Definitional equation for `drawTerminates`. -/
theorem drawTerminates_def (A N R Z M : ℕ) (u : ℕ → ℕ) :
    drawTerminates A N R Z M u = ∃ h : ℕ, (drawLoopState A N R Z M u h).isLeft := by rfl
/-- Characterization of `drawTerminates`. -/
@[simp, grind =]
theorem drawTerminates_iff (A N R Z M : ℕ) (u : ℕ → ℕ) :
    drawTerminates A N R Z M u ↔ ∃ h : ℕ, (drawLoopState A N R Z M u h).isLeft := by rfl

/-- First outer iteration at which Algorithm 1 accepts (or $0$ if it never terminates). -/
noncomputable def drawStopStep (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ :=
  by classical exact if h : drawTerminates A N R Z M u then Nat.find h else 0
private theorem drawStopStep_of_terminates {A N R Z M : ℕ} {u : ℕ → ℕ}
    (ht : drawTerminates A N R Z M u) :
    drawStopStep A N R Z M u = by classical exact Nat.find ht := by
  classical rw [drawStopStep]; split_ifs; rfl
private theorem drawStopStep_of_not_terminates {A N R Z M : ℕ} {u : ℕ → ℕ}
    (hnt : ¬ drawTerminates A N R Z M u) : drawStopStep A N R Z M u = 0 := by
  classical rw [drawStopStep]; exact dite_eq_right_iff.mpr fun ht ↦ (hnt ht).elim

/-- Complete output tuple $(X, Z', M', u_{\mathrm{out}})$ of Algorithm 1 upon termination. -/
noncomputable def drawOutput (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ × ℕ × ℕ × (ℕ → ℕ) :=
  match drawLoopState A N R Z M u (drawStopStep A N R Z M u) with
  | Sum.inl res => res | Sum.inr _ => (0, 0, 1, u)
/-- Returned bounded uniform draw $X \in [N]$ produced by Algorithm 1. -/
noncomputable def boundedDrawX (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ := (drawOutput A N R Z M u).1
/-- Residual state value $Z'$ produced by Algorithm 1. -/
noncomputable def boundedDrawZ (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ := (drawOutput A N R Z M u).2.1
/-- Residual modulus $M'$ produced by Algorithm 1. -/
noncomputable def boundedDrawM (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ := (drawOutput A N R Z M u).2.2.1
/-- Residual unconsumed source-digit stream produced by Algorithm 1. -/
noncomputable def boundedDrawStream (A N R Z M : ℕ) (u : ℕ → ℕ) : ℕ → ℕ :=
  (drawOutput A N R Z M u).2.2.2
/-- Accessor identity for `boundedDrawX`. -/
@[simp, grind =]
theorem boundedDrawX_eq (A N R Z M : ℕ) (u : ℕ → ℕ) :
    boundedDrawX A N R Z M u = (drawOutput A N R Z M u).1 := by rfl
/-- Accessor identity for `boundedDrawZ`. -/
@[simp, grind =]
theorem boundedDrawZ_eq (A N R Z M : ℕ) (u : ℕ → ℕ) :
    boundedDrawZ A N R Z M u = (drawOutput A N R Z M u).2.1 := by rfl
/-- Accessor identity for `boundedDrawM`. -/
@[simp, grind =]
theorem boundedDrawM_eq (A N R Z M : ℕ) (u : ℕ → ℕ) :
    boundedDrawM A N R Z M u = (drawOutput A N R Z M u).2.2.1 := by rfl
/-- Accessor identity for `boundedDrawStream`. -/
@[simp, grind =]
theorem boundedDrawStream_eq (A N R Z M : ℕ) (u : ℕ → ℕ) :
    boundedDrawStream A N R Z M u = (drawOutput A N R Z M u).2.2.2 := by rfl

/-- On termination, `drawStopStep > 0` and the state at `drawStopStep` is `Sum.inl (drawOutput)`. -/
theorem drawLoopState_stopStep_of_terminates {A N R Z M : ℕ} {u : ℕ → ℕ}
    (ht : drawTerminates A N R Z M u) :
    0 < drawStopStep A N R Z M u ∧
      drawLoopState A N R Z M u (drawStopStep A N R Z M u) = Sum.inl (drawOutput A N R Z M u) := by
  classical
  have hleft : (drawLoopState A N R Z M u (drawStopStep A N R Z M u)).isLeft := by
    rw [drawStopStep_of_terminates ht]; exact Nat.find_spec ht
  refine ⟨by by_contra h0; rw [show drawStopStep A N R Z M u = 0 by omega, drawLoopState_zero]
    at hleft; simp at hleft, ?_⟩
  cases hst : drawLoopState A N R Z M u (drawStopStep A N R Z M u) with
  | inl res => simp [drawOutput, hst] | inr _ => rw [hst] at hleft; simp at hleft

/-- Exact characterization of stopping at step $h + 1$. -/
theorem drawStopStep_eq_succ_iff {A N R Z M : ℕ} {u : ℕ → ℕ} {h : ℕ} :
    drawStopStep A N R Z M u = h + 1 ↔
      (drawLoopState A N R Z M u h).isRight ∧ (drawLoopState A N R Z M u (h + 1)).isLeft := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨hr, hl⟩ ↦ ?_⟩
  · have ht : drawTerminates A N R Z M u := by
      by_contra hnt; rw [drawStopStep_of_not_terminates hnt] at heq; omega
    have hfind : Nat.find ht = h + 1 := (drawStopStep_of_terminates ht).symm.trans heq
    have hmin : ¬ (drawLoopState A N R Z M u h).isLeft := Nat.find_min ht (by omega)
    have hspec : (drawLoopState A N R Z M u (h + 1)).isLeft := by
      rw [← hfind]; exact Nat.find_spec ht
    cases hst : drawLoopState A N R Z M u h <;> simp_all
  · have ht : drawTerminates A N R Z M u := ⟨h + 1, hl⟩
    rw [drawStopStep_of_terminates ht]; apply le_antisymm (Nat.find_min' ht hl); by_contra hlt
    cases hst : drawLoopState A N R Z M u (Nat.find ht) with
    | inl res => rw [drawLoopState_eq_inl_of_le hst (by omega : Nat.find ht ≤ h)] at hr; simp at hr
    | inr _ => have hsp := Nat.find_spec ht; rw [hst] at hsp; simp at hsp

/-- On acceptance at step $h + 1$, `drawOutput` equals the accepted result tuple. -/
theorem drawOutput_eq_of_acceptAt {A N R Z M : ℕ} {u : ℕ → ℕ} {h : ℕ}
    {res : ℕ × ℕ × ℕ × (ℕ → ℕ)} (hr : (drawLoopState A N R Z M u h).isRight)
    (hl : drawLoopState A N R Z M u (h + 1) = Sum.inl res) : drawOutput A N R Z M u = res := by
  rw [drawOutput, drawStopStep_eq_succ_iff.mpr ⟨hr, by rw [hl]; rfl⟩, hl]

/-! ### Measurability of Algorithm 1 -/

/-- Measurability of a function `x ↦ F (g x) x` branching on a measurable `ℕ`-valued index `g`. -/
theorem measurable_of_nat_cases {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → ℕ} (hg : Measurable g) {F : ℕ → α → β} (hF : ∀ m, Measurable (F m)) :
    Measurable (fun x ↦ F (g x) x) := fun s hs ↦ by
  rw [show (fun x ↦ F (g x) x) ⁻¹' s = ⋃ m : ℕ, (g ⁻¹' {m} ∩ (F m) ⁻¹' s) by ext x; simp]
  exact MeasurableSet.iUnion fun m ↦ (hg (measurableSet_singleton m)).inter (hF m hs)

private theorem measurable_sum_isLeft {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Sum.isLeft : α ⊕ β → Bool) := by
  rw [show (Sum.isLeft : α ⊕ β → Bool) = Sum.elim (fun _ ↦ true) (fun _ ↦ false) by
    ext x; cases x <;> rfl]; exact measurable_const.sumElim measurable_const

private theorem measurable_sum_isRight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Sum.isRight : α ⊕ β → Bool) := by
  rw [show (Sum.isRight : α ⊕ β → Bool) = Sum.elim (fun _ ↦ false) (fun _ ↦ true) by
    ext x; cases x <;> rfl]; exact measurable_const.sumElim measurable_const

/-- `expandLoop` is measurable as a function of `(Z, M, u)`. -/
theorem measurable_expandLoop (A N R : ℕ) :
    Measurable (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ expandLoop A N R p.1 p.2.1 p.2.2) :=
  measurable_of_nat_cases
    ((Measurable.of_discrete (f := expandSteps A N R)).comp (measurable_fst.comp measurable_snd))
    fun c ↦ ((measurable_appendDigits A c).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_shiftStream c).comp (measurable_snd.comp measurable_snd)))

/-- `drawAttempt` is measurable as a function of `(Z, M, u)`. -/
theorem measurable_drawAttempt (A N R : ℕ) :
    Measurable (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawAttempt A N R p.1 p.2.1 p.2.2) := by
  have hexp := measurable_expandLoop A N R
  have hZw := measurable_fst.comp hexp; have hMw := measurable_fst.comp (measurable_snd.comp hexp)
  have hu' := measurable_snd.comp (measurable_snd.comp hexp)
  have hq := (Measurable.of_discrete (f := (· / N))).comp hMw
  have hs := (Measurable.of_discrete (f := fun m : ℕ ↦ m - (m / N) * N)).comp hMw
  exact Measurable.ite (measurableSet_lt hZw (hq.mul measurable_const))
    (measurable_inl.comp (((Measurable.of_discrete (f := (· % N))).comp hZw).prodMk
      (((Measurable.of_discrete (f := (· / N))).comp hZw).prodMk (hq.prodMk hu'))))
    (measurable_inr.comp (((hMw.sub measurable_const).sub hZw).prodMk (hs.prodMk hu')))

/-- `drawLoopState ... h` is measurable in `(Z, M, u)` for every iteration $h$. -/
theorem measurable_drawLoopState (A N R h : ℕ) :
    Measurable (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawLoopState A N R p.1 p.2.1 p.2.2 h) := by
  induction h with
  | zero => exact measurable_inr
  | succ k ih =>
    rw [show (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawLoopState A N R p.1 p.2.1 p.2.2 (k + 1)) =
        (Sum.elim Sum.inl (fun q : ℕ × ℕ × (ℕ → ℕ) ↦ drawAttempt A N R q.1 q.2.1 q.2.2)) ∘
          (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawLoopState A N R p.1 p.2.1 p.2.2 k) by
      ext p; cases hst : drawLoopState A N R p.1 p.2.1 p.2.2 k <;> simp [drawLoopState_succ, hst]]
    exact (measurable_inl.sumElim (measurable_drawAttempt A N R)).comp ih

/-- The terminating event is measurable in `(Z, M, u)`. -/
theorem measurableSet_drawTerminates (A N R : ℕ) :
    MeasurableSet {p : ℕ × ℕ × (ℕ → ℕ) | drawTerminates A N R p.1 p.2.1 p.2.2} := by
  rw [show {p : ℕ × ℕ × (ℕ → ℕ) | drawTerminates A N R p.1 p.2.1 p.2.2} =
      ⋃ h : ℕ, (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ (drawLoopState A N R p.1 p.2.1 p.2.2 h).isLeft) ⁻¹'
        {true} by ext p; simp [drawTerminates_iff]]
  exact MeasurableSet.iUnion fun h ↦
    (measurable_sum_isLeft.comp (measurable_drawLoopState A N R h)) (measurableSet_singleton true)

/-- The stopping step `drawStopStep` is measurable in `(Z, M, u)`. -/
theorem measurable_drawStopStep (A N R : ℕ) :
    Measurable (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawStopStep A N R p.1 p.2.1 p.2.2) :=
  measurable_to_countable' fun k ↦ match k with
  | 0 => by
    rw [show (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawStopStep A N R p.1 p.2.1 p.2.2) ⁻¹' {0} =
        {p | drawTerminates A N R p.1 p.2.1 p.2.2}ᶜ by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
      exact ⟨fun h0 ht ↦ by have := (drawLoopState_stopStep_of_terminates ht).1; omega,
        drawStopStep_of_not_terminates⟩]
    exact (measurableSet_drawTerminates A N R).compl
  | h + 1 => by
    rw [show (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawStopStep A N R p.1 p.2.1 p.2.2) ⁻¹' {h + 1} =
        ((fun p : ℕ × ℕ × (ℕ → ℕ) ↦ (drawLoopState A N R p.1 p.2.1 p.2.2 h).isRight) ⁻¹' {true}) ∩
        ((fun p : ℕ × ℕ × (ℕ → ℕ) ↦ (drawLoopState A N R p.1 p.2.1 p.2.2 (h + 1)).isLeft) ⁻¹'
          {true}) by ext p; simp [drawStopStep_eq_succ_iff]]
    exact ((measurable_sum_isRight.comp (measurable_drawLoopState A N R h))
      (measurableSet_singleton true)).inter
      ((measurable_sum_isLeft.comp (measurable_drawLoopState A N R (h + 1)))
        (measurableSet_singleton true))

/-- The full output tuple `drawOutput` is measurable in `(Z, M, u)`. -/
theorem measurable_drawOutput (A N R : ℕ) :
    Measurable (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ drawOutput A N R p.1 p.2.1 p.2.2) := by
  let F (k : ℕ) (q : ℕ × ℕ × (ℕ → ℕ)) : ℕ × ℕ × ℕ × (ℕ → ℕ) :=
    match drawLoopState A N R q.1 q.2.1 q.2.2 k with
    | Sum.inl r => r | Sum.inr _ => (0, 0, 1, q.2.2)
  change Measurable (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ F (drawStopStep A N R p.1 p.2.1 p.2.2) p)
  refine measurable_of_nat_cases (measurable_drawStopStep A N R) fun k ↦ ?_
  rw [show F k = fun q ↦ if (drawLoopState A N R q.1 q.2.1 q.2.2 k).isLeft then
      Sum.elim id (fun _ ↦ (0, 0, 1, fun _ ↦ 0)) (drawLoopState A N R q.1 q.2.1 q.2.2 k)
    else (0, 0, 1, q.2.2) by
      ext q <;> cases hst : drawLoopState A N R q.1 q.2.1 q.2.2 k <;> simp [F, hst]]
  exact Measurable.ite
    ((measurable_sum_isLeft.comp (measurable_drawLoopState A N R k)) (measurableSet_singleton true))
    ((measurable_id.sumElim measurable_const).comp (measurable_drawLoopState A N R k))
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))))

/-- `boundedDrawX` is measurable as a function of random variables `(Z, M, U)`. -/
theorem measurable_boundedDrawX {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U) :
    Measurable (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) :=
  measurable_fst.comp ((measurable_drawOutput A N R).comp (hZ.prodMk (hM.prodMk hU)))
/-- `boundedDrawZ` is measurable as a function of random variables `(Z, M, U)`. -/
theorem measurable_boundedDrawZ {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U) :
    Measurable (fun ω ↦ boundedDrawZ A N R (Z ω) (M ω) (U ω)) :=
  (measurable_fst.comp measurable_snd).comp
    ((measurable_drawOutput A N R).comp (hZ.prodMk (hM.prodMk hU)))
/-- `boundedDrawM` is measurable as a function of random variables `(Z, M, U)`. -/
theorem measurable_boundedDrawM {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U) :
    Measurable (fun ω ↦ boundedDrawM A N R (Z ω) (M ω) (U ω)) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
    ((measurable_drawOutput A N R).comp (hZ.prodMk (hM.prodMk hU)))
/-- `boundedDrawStream` is measurable as a function of random variables `(Z, M, U)`. -/
theorem measurable_boundedDrawStream {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U) :
    Measurable (fun ω ↦ boundedDrawStream A N R (Z ω) (M ω) (U ω)) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
    ((measurable_drawOutput A N R).comp (hZ.prodMk (hM.prodMk hU)))

/-! ### Inductive loop invariant and Proposition 2 -/

/-- Event that Algorithm 1 is still active (has not yet accepted) at iteration $h$. -/
def drawActive {Ω : Type*} (A N R : ℕ) (Z M : Ω → ℕ) (U : Ω → ℕ → ℕ) (h : ℕ) : Set Ω :=
  {ω | (drawLoopState A N R (Z ω) (M ω) (U ω) h).isRight}
/-- Definitional equation for `drawActive`. -/
theorem drawActive_def {Ω : Type*} (A N R : ℕ) (Z M : Ω → ℕ) (U : Ω → ℕ → ℕ) (h : ℕ) :
    drawActive A N R Z M U h = {ω | (drawLoopState A N R (Z ω) (M ω) (U ω) h).isRight} := by rfl

/-- Active state tuple $(Z_h, M_h, u_h)$ at iteration $h$ of Algorithm 1 (or default `(0, 0, u)`
if Algorithm 1 has already accepted). -/
def drawState (A N R Z M : ℕ) (u : ℕ → ℕ) (h : ℕ) : ℕ × ℕ × (ℕ → ℕ) :=
  match drawLoopState A N R Z M u h with | Sum.inr st => st | Sum.inl _ => (0, 0, u)

/-- Expanded state tuple after the radix-$A$ expansion loop at iteration $h$ of Algorithm 1. -/
def expandState (A N R Z M : ℕ) (u : ℕ → ℕ) (h : ℕ) : ℕ × ℕ × (ℕ → ℕ) :=
  let s := drawState A N R Z M u h; expandLoop A N R s.1 s.2.1 s.2.2

/-- Definitional equation for `expandState`. -/
theorem expandState_def (A N R Z M : ℕ) (u : ℕ → ℕ) (h : ℕ) :
    expandState A N R Z M u h =
      let s := drawState A N R Z M u h; expandLoop A N R s.1 s.2.1 s.2.2 := by rfl

/-- On the active event at iteration $h$, `drawLoopState` equals `Sum.inr (drawState ...)`. -/
theorem drawLoopState_eq_inr_of_active {Ω : Type*} {A N R h : ℕ} {Z M : Ω → ℕ}
    {U : Ω → ℕ → ℕ} {ω : Ω} (hact : ω ∈ drawActive A N R Z M U h) :
    drawLoopState A N R (Z ω) (M ω) (U ω) h = Sum.inr (drawState A N R (Z ω) (M ω) (U ω) h) := by
  cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) h with
  | inl _ => simp [drawActive_def, hst] at hact | inr _ => simp [drawState, hst]

private theorem drawActive_succ_subset {Ω : Type*} (A N R : ℕ) (Z M : Ω → ℕ) (U : Ω → ℕ → ℕ)
    (h : ℕ) : drawActive A N R Z M U (h + 1) ⊆ drawActive A N R Z M U h := fun ω hω ↦ by
  cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) h with
  | inl _ => simp [drawActive_def, drawLoopState_succ, hst] at hω
  | inr _ => simp [drawActive_def, hst]

/-- The active event `drawActive A N R Z M U h` is measurable. -/
theorem measurableSet_drawActive {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U)
    (h : ℕ) : MeasurableSet (drawActive A N R Z M U h) :=
  (measurable_sum_isRight.comp ((measurable_drawLoopState A N R h).comp
    (hZ.prodMk (hM.prodMk hU)))) (measurableSet_singleton true)

/-- The active state tuple `drawState ... h` is measurable in `(Z, M, U)`. -/
theorem measurable_drawState {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U)
    (h : ℕ) : Measurable (fun ω ↦ drawState A N R (Z ω) (M ω) (U ω) h) := by
  rw [show (fun ω ↦ drawState A N R (Z ω) (M ω) (U ω) h) = fun ω ↦
      if (drawLoopState A N R (Z ω) (M ω) (U ω) h).isRight then
        Sum.elim (fun _ ↦ (0, 0, fun _ ↦ 0)) id (drawLoopState A N R (Z ω) (M ω) (U ω) h)
      else (0, 0, U ω) by
    ext ω <;> cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) h <;> simp [drawState, hst]]
  exact Measurable.ite (measurableSet_drawActive hZ hM hU h)
    ((measurable_const.sumElim measurable_id).comp ((measurable_drawLoopState A N R h).comp
      (hZ.prodMk (hM.prodMk hU)))) (measurable_const.prodMk (measurable_const.prodMk hU))

/-- Decomposition of the measure of a measurable set $S$ into the countable sum of its fibers
under a measurable map into a countable space. -/
theorem measure_eq_tsum_fiber {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {μ : Measure Ω} {S : Set Ω} (hS : MeasurableSet S)
    {f : Ω → ι} (hf : Measurable f) : μ S = ∑' i : ι, μ (S ∩ {ω | f ω = i}) := by
  conv_lhs => rw [show S = ⋃ i : ι, (S ∩ {ω | f ω = i}) by ext ω; simp]
  exact measure_iUnion (f := fun i : ι ↦ S ∩ {ω | f ω = i})
    (fun _ _ hne ↦ Set.disjoint_iff.mpr fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ hne (h1.symm.trans h2))
    (fun i ↦ hS.inter (hf (measurableSet_singleton i)))

private theorem measure_eq_card_mul_of_ae_biUnion {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Set Ω} {I : Finset ι} {f : ι → Set Ω} {c : ENNReal}
    (hae : S =ᵐ[μ] ⋃ i ∈ I, f i) (hdisj : (I : Set ι).PairwiseDisjoint f)
    (hmeas : ∀ i ∈ I, MeasurableSet (f i)) (hval : ∀ i ∈ I, μ (f i) = c) :
    μ S = (I.card : ENNReal) * c := by
  rw [measure_congr hae, measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hval,
    Finset.sum_const, nsmul_eq_mul]

/-- The expanded modulus at iteration $h$ equals $A^{\mathrm{expandSteps}(m)} \cdot m$ when the
pre-expansion modulus is $m$. -/
theorem expandState_snd_eq {A N R Z M h m : ℕ} {u : ℕ → ℕ}
    (hm : (drawState A N R Z M u h).2.1 = m) :
    (expandState A N R Z M u h).2.1 = A ^ expandSteps A N R m * m := by
  simp only [expandState, hm, expandLoop_def]

/-- Range bound for the expanded state value at iteration $h$. -/
theorem expandState_fst_lt {A N R Z M h m : ℕ} {u : ℕ → ℕ}
    (hm : (drawState A N R Z M u h).2.1 = m) (hz : (drawState A N R Z M u h).1 < m)
    (hu : ∀ i, (drawState A N R Z M u h).2.2 i < A) :
    (expandState A N R Z M u h).1 < A ^ expandSteps A N R m * m := by
  simp only [expandState, hm, expandLoop_def]; exact appendDigits_lt hz fun i ↦ hu i.1

/-- Inductive loop invariant for Algorithm 1 at outer iteration $h$: conditional on remaining
active with modulus $m$, the state $Z_h$ is uniform on $[m]$, the unconsumed digit stream has
law `streamMeasure A`, and both are independent of the external variable $Y$. -/
def LoopInv {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z M : Ω → ℕ) (Y : Ω → α) (U : Ω → ℕ → ℕ) (A N R h : ℕ) : Prop :=
  (∀ᵐ ω ∂μ, ω ∈ drawActive A N R Z M U h →
    0 < (drawState A N R (Z ω) (M ω) (U ω) h).2.1 ∧
      (drawState A N R (Z ω) (M ω) (U ω) h).1 < (drawState A N R (Z ω) (M ω) (U ω) h).2.1) ∧
  ∀ m : ℕ, 0 < m → ∀ z < m, ∀ F : Set (ℕ → ℕ), MeasurableSet F →
    ∀ B : Set α, MeasurableSet B →
      μ (drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).1 = z ∧
            (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m} ∩
          {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.2 ∈ F} ∩ Y ⁻¹' B) =
        (μ (drawActive A N R Z M U h ∩
            {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m}) / (m : ENNReal)) *
          streamMeasure A F * μ (Y ⁻¹' B)

/-- Almost-sure range invariant extracted from `LoopInv`. -/
theorem LoopInv.ae_lt {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ} {A N R h : ℕ}
    (hI : LoopInv μ Z M Y U A N R h) :
    ∀ᵐ ω ∂μ, ω ∈ drawActive A N R Z M U h →
      0 < (drawState A N R (Z ω) (M ω) (U ω) h).2.1 ∧
        (drawState A N R (Z ω) (M ω) (U ω) h).1 < (drawState A N R (Z ω) (M ω) (U ω) h).2.1 :=
  hI.1

private theorem ennreal_div_mul_one_div_pow (a : ENNReal) (m A c : ℕ) :
    (a / (m : ENNReal)) * (1 / (A : ENNReal) ^ c) = a / ((A ^ c * m : ℕ) : ENNReal) := by
  rw [div_eq_mul_inv, one_div, div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top m))
      (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top A))),
    mul_assoc, mul_comm (m : ENNReal)⁻¹]

/-- Any random variable on a probability space is independent of the constant `Unit`-valued map. -/
theorem indepFun_unit {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → α) : IndepFun X (fun _ : Ω ↦ ()) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨⟨⟩, ht⟩
  · simp
  · have ht_univ : t = univ := Set.eq_univ_of_forall fun u ↦ by cases u; exact ht
    simp [ht_univ]

/-- Under `LoopInv`, almost surely on the active event every unconsumed stream digit is `< A`. -/
theorem ae_digits_lt_of_inv {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R h : ℕ} (hA : 0 < A) (hI : LoopInv μ Z M Y U A N R h) :
    ∀ᵐ ω ∂μ, ω ∈ drawActive A N R Z M U h →
      ∀ i : ℕ, (drawState A N R (Z ω) (M ω) (U ω) h).2.2 i < A := by
  let st (ω : Ω) := drawState A N R (Z ω) (M ω) (U ω) h
  let act := drawActive A N R Z M U h; let Fbad : Set (ℕ → ℕ) := {v | ¬ ∀ i : ℕ, v i < A}
  have hFm : MeasurableSet Fbad := by
    rw [show Fbad = (⋂ i : ℕ, (Function.eval i : (ℕ → ℕ) → ℕ) ⁻¹' (Finset.range A : Set ℕ))ᶜ by
      ext v; simp [Fbad]]
    exact (MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (Finset.measurableSet _)).compl
  have hF0 : streamMeasure A Fbad = 0 := ae_iff.mp (ae_lt_streamMeasure hA)
  rw [ae_iff]; refine measure_mono_null (t :=
      {ω | ¬ (ω ∈ act → 0 < (st ω).2.1 ∧ (st ω).1 < (st ω).2.1)} ∪
      ⋃ p : ℕ × ℕ, if 0 < p.2 ∧ p.1 < p.2 then
        act ∩ {ω | (st ω).1 = p.1 ∧ (st ω).2.1 = p.2} ∩ {ω | (st ω).2.2 ∈ Fbad} else ∅) ?_
    (measure_union_null (ae_iff.mp hI.1) (measure_iUnion_null fun p ↦ by
      split_ifs with hp
      · simpa [hF0] using hI.2 p.2 hp.1 p.1 hp.2 Fbad hFm univ MeasurableSet.univ
      · simp))
  intro ω hω; push Not at hω
  by_cases hg : 0 < (st ω).2.1 ∧ (st ω).1 < (st ω).2.1
  · right; refine mem_iUnion.mpr ⟨((st ω).1, (st ω).2.1), ?_⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hg).elim]
    exact ⟨⟨hω.1, rfl, rfl⟩, by change ¬ ∀ i, (st ω).2.2 i < A; push Not; exact hω.2⟩
  · exact Or.inl fun hact ↦ hg (hact hω.1)

private theorem expand_step_measure {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R h : ℕ} (hA : 2 ≤ A) (hI : LoopInv μ Z M Y U A N R h)
    {m w : ℕ} (hm : 0 < m) (hw : w < A ^ expandSteps A N R m * m)
    {F : Set (ℕ → ℕ)} (hF : MeasurableSet F) {B : Set α} (hB : MeasurableSet B) :
    μ (drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m ∧
          (expandState A N R (Z ω) (M ω) (U ω) h).1 = w} ∩
        {ω | (expandState A N R (Z ω) (M ω) (U ω) h).2.2 ∈ F} ∩ Y ⁻¹' B) =
      (μ (drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m}) /
        ((A ^ expandSteps A N R m * m : ℕ) : ENNReal)) * streamMeasure A F * μ (Y ⁻¹' B) := by
  have hApos : 0 < A := by omega
  set c := expandSteps A N R m
  obtain ⟨z₀, d₀, hz₀, hd₀, hiff⟩ := exists_unique_digits_of_lt hApos hw
  let F' : Set (ℕ → ℕ) := {v | (∀ i : Fin c, v i = d₀ i) ∧ shiftStream c v ∈ F}
  have hF' : MeasurableSet F' := by
    rw [show F' = (⋂ i : Fin c, (Function.eval (i : ℕ) : (ℕ → ℕ) → ℕ) ⁻¹' {d₀ i}) ∩
      shiftStream c ⁻¹' F by ext v; simp [F']]
    exact (MeasurableSet.iInter fun i : Fin c ↦ (measurable_pi_apply (i : ℕ))
      (measurableSet_singleton _)).inter ((measurable_shiftStream c) hF)
  have hae_eq : (drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m ∧
          (expandState A N R (Z ω) (M ω) (U ω) h).1 = w} ∩
        {ω | (expandState A N R (Z ω) (M ω) (U ω) h).2.2 ∈ F} ∩ Y ⁻¹' B : Set Ω) =ᵐ[μ]
      drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).1 = z₀ ∧
          (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m} ∩
        {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.2 ∈ F'} ∩ Y ⁻¹' B := by
    filter_upwards [hI.1, ae_digits_lt_of_inv hApos hI] with ω hω1 hω2
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
    refine ⟨fun ⟨⟨⟨hact, hm0, hw0⟩, hF0⟩, hB0⟩ ↦ ?_, fun ⟨⟨⟨hact, hz0, hm0⟩, ⟨hd, hF0⟩⟩, hB0⟩ ↦ ?_⟩
    · simp only [expandState, hm0, expandLoop_def] at hw0 hF0
      have hu := (hiff _ _).mp ⟨hm0 ▸ (hω1 hact).2, fun i : Fin c ↦ hω2 hact i.1, hw0⟩
      exact ⟨⟨⟨hact, hu.1, hm0⟩, ⟨hu.2, hF0⟩⟩, hB0⟩
    · have hu := (hiff _ _).mpr ⟨hz0, hd⟩
      exact ⟨⟨⟨hact, hm0, by simpa [expandState, hm0, expandLoop_def] using hu.2.2⟩,
        by simpa [expandState, hm0, expandLoop_def] using hF0⟩, hB0⟩
  rw [measure_congr hae_eq, hI.2 m hm z₀ hz₀ F' hF' B hB,
    streamMeasure_prefix_inter_shift hApos c d₀ hd₀ hF,
    show ∀ a b d e : ENNReal, a * (b * d) * e = (a * b) * d * e by intros; ring,
    ennreal_div_mul_one_div_pow]

/-- Under `LoopInv`, the measure of the event that the expanded state lands in a finite subset
$I \subseteq [A^c m]$ is $(|I| / (A^c m))$ times the active-$m$-fiber measure. -/
theorem measure_expand_finset_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R h m : ℕ} (hA : 2 ≤ A) (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U)
    (hI : LoopInv μ Z M Y U A N R h) (hm : 0 < m)
    (I : Finset ℕ) (hI_lt : ∀ w ∈ I, w < A ^ expandSteps A N R m * m) :
    μ (drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m ∧
          (expandState A N R (Z ω) (M ω) (U ω) h).1 ∈ I}) =
      ((I.card : ENNReal) / ((A ^ expandSteps A N R m * m : ℕ) : ENNReal)) *
        μ (drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m}) := by
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure (by omega)
  have hst_m := measurable_drawState (A := A) (N := N) (R := R) hZ hM hU h
  have hexp_m : Measurable (fun ω ↦ (expandState A N R (Z ω) (M ω) (U ω) h).1) :=
    measurable_fst.comp ((measurable_expandLoop A N R).comp hst_m)
  have h := measure_eq_card_mul_of_ae_biUnion (μ := μ) (I := I)
    (S := drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m ∧
      (expandState A N R (Z ω) (M ω) (U ω) h).1 ∈ I})
    (f := fun w ↦ drawActive A N R Z M U h ∩ {ω | (drawState A N R (Z ω) (M ω) (U ω) h).2.1 = m ∧
        (expandState A N R (Z ω) (M ω) (U ω) h).1 = w} ∩
      {ω | (expandState A N R (Z ω) (M ω) (U ω) h).2.2 ∈ (univ : Set (ℕ → ℕ))} ∩ Y ⁻¹' univ)
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_univ, preimage_univ, and_true]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨_, h3, h1, h2, rfl⟩,
        fun ⟨_, hw, h1, h2, h3⟩ ↦ ⟨h1, h2, h3 ▸ hw⟩⟩)
    (fun _ _ _ _ hne ↦ Set.disjoint_iff.mpr fun ω hω ↦ by
      rcases hω with ⟨⟨⟨⟨_, _, h1⟩, _⟩, _⟩, ⟨⟨⟨_, _, h2⟩, _⟩, _⟩⟩
      exact hne (h1.symm.trans h2))
    (fun _ _ ↦ (((measurableSet_drawActive hZ hM hU h).inter
      (((measurable_fst.comp (measurable_snd.comp hst_m)) (measurableSet_singleton _)).inter
        (hexp_m (measurableSet_singleton _)))).inter MeasurableSet.univ).inter MeasurableSet.univ)
    (fun w hw ↦ by
      simpa using expand_step_measure hA hI hm (hI_lt w hw) MeasurableSet.univ MeasurableSet.univ)
  rw [h, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow]; ring

/-- Inductive loop invariant of Algorithm 1: at every outer iteration $h \in \mathbb{N}$, `LoopInv`
holds and the active-state probability decays geometrically at rate $R^{-h}$. -/
theorem drawLoop_invariant {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZMY : IsUniformStateIndep μ Z M Y)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hY : Measurable Y) (hU_meas : Measurable U) (h : ℕ) :
    LoopInv μ Z M Y U A N R h ∧ μ (drawActive A N R Z M U h) ≤ (1 / (R : ENNReal)) ^ h := by
  have hApos : 0 < A := by omega
  have hZM : IsUniformState μ Z M := ((isUniformStateIndep_iff _ _ _ _).mp hZMY).1
  let act := drawActive A N R Z M U
  let st (k : ℕ) (ω : Ω) := drawState A N R (Z ω) (M ω) (U ω) k
  let ew (k : ℕ) (ω : Ω) := expandState A N R (Z ω) (M ω) (U ω) k
  have hMs_m : ∀ k, Measurable (fun ω ↦ (st k ω).2.1) := fun k ↦
    (measurable_fst.comp measurable_snd).comp (measurable_drawState hZ hM hU_meas k)
  induction h with
  | zero =>
    have hact0 : drawActive A N R Z M U 0 = univ := by ext ω; simp [drawActive_def]
    refine ⟨⟨hZM.ae_lt.mono fun _ hω _ ↦ hω, fun m hm z hz F hF B hB ↦ ?_⟩, by simp [hact0]⟩
    rw [show drawActive A N R Z M U 0 ∩ {ω | (st 0 ω).1 = z ∧ (st 0 ω).2.1 = m} ∩
          {ω | (st 0 ω).2.2 ∈ F} ∩ Y ⁻¹' B =
          ((fun ω ↦ ((Z ω, M ω), Y ω)) ⁻¹' ({(z, m)} ×ˢ B)) ∩ U ⁻¹' F by
        ext ω; simp only [st, hact0, univ_inter, mem_inter_iff, mem_ofPred_eq, mem_preimage,
          mem_prod, mem_singleton_iff, Prod.mk.injEq, drawState, drawLoopState_zero]; tauto,
      hIndep.measure_inter_preimage_eq_mul ({(z, m)} ×ˢ B) F
        ((measurableSet_singleton _).prod hB) hF,
      show (fun ω ↦ ((Z ω, M ω), Y ω)) ⁻¹' ({(z, m)} ×ˢ B) = {ω | Z ω = z ∧ M ω = m} ∩ Y ⁻¹' B by
        ext ω; simp [Prod.ext_iff],
      hZMY.measure_inter_preimage hm hz hB, ← Measure.map_apply hU_meas hF,
      hU.map_eq_streamMeasure hApos hU_meas, hact0, univ_inter, mul_right_comm]; rfl
  | succ h ih =>
    rcases ih with ⟨hI_h, hbound_h⟩
    have hae_dig := ae_digits_lt_of_inv hApos hI_h
    have hact_sub := drawActive_succ_subset A N R Z M U h
    have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hApos
    have hst_m1 := measurable_drawState (A := A) (N := N) (R := R) hZ hM hU_meas (h + 1)
    have hstep_act : ∀ {ω}, ω ∈ act h → drawLoopState A N R (Z ω) (M ω) (U ω) (h + 1) =
        drawAttempt A N R (st h ω).1 (st h ω).2.1 (st h ω).2.2 := fun h0 ↦ by
      rw [drawLoopState_succ, drawLoopState_eq_inr_of_active h0]
    have hact1_iff : ∀ {ω}, ω ∈ act (h + 1) ↔
        ω ∈ act h ∧ ¬ (ew h ω).1 < ((ew h ω).2.1 / N) * N := fun {ω} ↦
      ⟨fun h1 ↦ ⟨hact_sub h1, fun hlt ↦ by
          have hst := (hstep_act (hact_sub h1)).trans (drawAttempt_eq_inl hlt)
          rw [show ω ∈ act (h + 1) ↔ (drawLoopState A N R (Z ω) (M ω) (U ω) (h + 1)).isRight from
            Iff.rfl, hst] at h1; simp at h1⟩,
        fun ⟨h0, hge⟩ ↦ by
          have hst := (hstep_act h0).trans (drawAttempt_eq_inr hge)
          rw [show ω ∈ act (h + 1) ↔ (drawLoopState A N R (Z ω) (M ω) (U ω) (h + 1)).isRight from
            Iff.rfl, hst]; rfl⟩
    have hstate_rej : ∀ {ω}, ω ∈ act h → ¬ (ew h ω).1 < ((ew h ω).2.1 / N) * N →
        st (h + 1) ω = ((ew h ω).2.1 - 1 - (ew h ω).1,
          (ew h ω).2.1 - ((ew h ω).2.1 / N) * N, (ew h ω).2.2) := fun h0 hge ↦ by
      have hst1 := (hstep_act h0).trans (drawAttempt_eq_inr hge)
      simp only [st, drawState, hst1]; rfl
    have hae_succ : ∀ᵐ ω ∂μ, ω ∈ act (h + 1) →
        0 < (st (h + 1) ω).2.1 ∧ (st (h + 1) ω).1 < (st (h + 1) ω).2.1 := by
      filter_upwards [hI_h.1, hae_dig] with ω hω1 hω2 h1
      obtain ⟨h0, hge⟩ := hact1_iff.mp h1
      have hZw : (ew h ω).1 < (ew h ω).2.1 := by
        rw [expandState_snd_eq rfl]; exact expandState_fst_lt rfl (hω1 h0).2 (hω2 h0)
      rw [hstate_rej h0 hge]; dsimp only; have := Nat.div_mul_le_self (ew h ω).2.1 N; omega
    have hinv_succ : ∀ m' : ℕ, 0 < m' → ∀ z' < m', ∀ F : Set (ℕ → ℕ), MeasurableSet F →
        ∀ B : Set α, MeasurableSet B →
          μ (act (h + 1) ∩ {ω | (st (h + 1) ω).1 = z' ∧ (st (h + 1) ω).2.1 = m'} ∩
              {ω | (st (h + 1) ω).2.2 ∈ F} ∩ Y ⁻¹' B) =
            (μ (act (h + 1) ∩ {ω | (st (h + 1) ω).2.1 = m'}) / (m' : ENNReal)) *
              streamMeasure A F * μ (Y ⁻¹' B) := by
      intro m' hm'
      let rem (m : ℕ) := A ^ expandSteps A N R m * m - ((A ^ expandSteps A N R m * m) / N) * N
      let C : ENNReal := ∑' m : ℕ, if 0 < m ∧ rem m = m' then
        μ (act h ∩ {ω | (st h ω).2.1 = m}) / ((A ^ expandSteps A N R m * m : ℕ) : ENNReal) else 0
      have hfactor : ∀ z' < m', ∀ F : Set (ℕ → ℕ), MeasurableSet F →
          ∀ B : Set α, MeasurableSet B →
            μ (act (h + 1) ∩ {ω | (st (h + 1) ω).1 = z' ∧ (st (h + 1) ω).2.1 = m'} ∩
                {ω | (st (h + 1) ω).2.2 ∈ F} ∩ Y ⁻¹' B) = C * streamMeasure A F * μ (Y ⁻¹' B) := by
        intro z' hz' F hF B hB
        set S : Set Ω := act (h + 1) ∩ {ω | (st (h + 1) ω).1 = z' ∧ (st (h + 1) ω).2.1 = m'} ∩
          {ω | (st (h + 1) ω).2.2 ∈ F} ∩ Y ⁻¹' B
        have hS_m : MeasurableSet S :=
          ((((measurableSet_drawActive hZ hM hU_meas (h + 1)).inter
            (((measurable_fst.comp hst_m1) (measurableSet_singleton _)).inter
              ((hMs_m (h + 1)) (measurableSet_singleton _)))).inter
            (((measurable_snd.comp measurable_snd).comp hst_m1) hF)).inter (hY hB))
        rw [measure_eq_tsum_fiber hS_m (hMs_m h)]
        have hterm : ∀ m : ℕ, μ (S ∩ {ω | (st h ω).2.1 = m}) =
            (if 0 < m ∧ rem m = m' then
              μ (act h ∩ {ω | (st h ω).2.1 = m}) / ((A ^ expandSteps A N R m * m : ℕ) : ENNReal)
            else 0) * streamMeasure A F * μ (Y ⁻¹' B) := by
          intro m; by_cases hmc : 0 < m ∧ rem m = m'
          · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hmc).elim]; rcases hmc with ⟨hm_pos, hrem⟩
            let Mw := A ^ expandSteps A N R m * m; let w := Mw - 1 - z'
            have hMw_ge : (Mw / N) * N ≤ Mw := Nat.div_mul_le_self Mw N
            have hw_lt : w < Mw := by dsimp only [w, Mw, rem] at hrem hMw_ge ⊢; omega
            have hae_sl : (S ∩ {ω | (st h ω).2.1 = m} : Set Ω) =ᵐ[μ]
                act h ∩ {ω | (st h ω).2.1 = m ∧ (ew h ω).1 = w} ∩
                  {ω | (ew h ω).2.2 ∈ F} ∩ Y ⁻¹' B := by
              filter_upwards [hI_h.1, hae_dig] with ω hω1 hω2
              simp only [S, mem_inter_iff, mem_ofPred_eq, mem_preimage]
              refine ⟨fun ⟨⟨⟨⟨h1, hz1, _⟩, hF1⟩, hB1⟩, hm0⟩ ↦ ?_,
                fun ⟨⟨⟨h0, hm0, hw0⟩, hF0⟩, hB0⟩ ↦ ?_⟩
              · obtain ⟨h0, hge⟩ := hact1_iff.mp h1
                have hMw_eq : (ew h ω).2.1 = Mw := expandState_snd_eq hm0
                have hZw_lt : (ew h ω).1 < Mw := expandState_fst_lt hm0 (hm0 ▸ (hω1 h0).2) (hω2 h0)
                rw [hstate_rej h0 hge] at hz1 hF1
                refine ⟨⟨⟨h0, hm0, ?_⟩, hF1⟩, hB1⟩
                dsimp only at hz1; rw [hMw_eq] at hz1
                dsimp only [w, Mw, rem] at hrem hMw_ge ⊢; omega
              · have hMw_eq : (ew h ω).2.1 = Mw := expandState_snd_eq hm0
                have hge : ¬ (ew h ω).1 < ((ew h ω).2.1 / N) * N := by
                  rw [hw0, hMw_eq]; dsimp only [w, Mw, rem] at hrem hMw_ge ⊢; omega
                refine ⟨⟨⟨⟨hact1_iff.mpr ⟨h0, hge⟩, ?_, ?_⟩, ?_⟩, hB0⟩, hm0⟩
                · rw [hstate_rej h0 hge, hMw_eq, hw0]
                  dsimp only [w, Mw, rem] at hrem hMw_ge ⊢; omega
                · rw [hstate_rej h0 hge, hMw_eq]; exact hrem
                · simpa [hstate_rej h0 hge] using hF0
            rw [measure_congr hae_sl]; exact expand_step_measure hA hI_h hm_pos hw_lt hF hB
          · rw [ite_eq_right_iff.mpr fun hy ↦ (hmc hy).elim, zero_mul, zero_mul]
            exact measure_mono_null
              (t := {ω | ¬ (ω ∈ act h → 0 < (st h ω).2.1 ∧ (st h ω).1 < (st h ω).2.1)})
              (fun ω ⟨⟨⟨⟨h1, _, hm1⟩, _⟩, _⟩, hm0⟩ hg ↦ by
                obtain ⟨h0, hge⟩ := hact1_iff.mp h1
                rw [hstate_rej h0 hge, expandState_snd_eq hm0] at hm1
                exact hmc ⟨hm0 ▸ (hg h0).1, hm1⟩) (ae_iff.mp hI_h.1)
        simp_rw [hterm, ENNReal.tsum_mul_right]; rfl
      have hC_eq : C = μ (act (h + 1) ∩ {ω | (st (h + 1) ω).2.1 = m'}) / (m' : ENNReal) := by
        have hm_sum := measure_eq_card_mul_of_ae_biUnion (μ := μ) (I := Finset.range m')
          (S := act (h + 1) ∩ {ω | (st (h + 1) ω).2.1 = m'})
          (f := fun z' ↦ act (h + 1) ∩ {ω | (st (h + 1) ω).1 = z' ∧ (st (h + 1) ω).2.1 = m'} ∩
            {ω | (st (h + 1) ω).2.2 ∈ (univ : Set (ℕ → ℕ))} ∩ Y ⁻¹' univ)
          (by filter_upwards [hae_succ] with ω hω
              simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, preimage_univ, and_true,
                mem_iUnion, Finset.mem_range]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(st (h + 1) ω).1, by rw [← h2]; exact (hω h1).2, h1, rfl, h2⟩,
                fun ⟨_, _, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩)
          (fun _ _ _ _ hne ↦ Set.disjoint_iff.mpr fun ω hω ↦ by
            rcases hω with ⟨⟨⟨⟨_, h1, _⟩, _⟩, _⟩, ⟨⟨⟨_, h2, _⟩, _⟩, _⟩⟩
            exact hne (h1.symm.trans h2))
          (fun _ _ ↦ (((measurableSet_drawActive hZ hM hU_meas (h + 1)).inter
            (((measurable_fst.comp hst_m1) (measurableSet_singleton _)).inter
              ((hMs_m (h + 1)) (measurableSet_singleton _)))).inter MeasurableSet.univ).inter
            MeasurableSet.univ)
          (fun z' hz' ↦ by
            simpa using hfactor z' (Finset.mem_range.mp hz') univ MeasurableSet.univ univ
              MeasurableSet.univ)
        rw [Finset.card_range] at hm_sum
        rw [hm_sum, mul_comm (m' : ENNReal) C,
          ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hm'.ne') (ENNReal.natCast_ne_top m')]
      intro z' hz' F hF B hB; rw [hfactor z' hz' F hF B hB, hC_eq]
    have hbound_succ : μ (act (h + 1)) ≤ (1 / (R : ENNReal)) ^ (h + 1) := by
      have hslice_le : ∀ m : ℕ, μ (act (h + 1) ∩ {ω | (st h ω).2.1 = m}) ≤
          μ (act h ∩ {ω | (st h ω).2.1 = m}) * (1 / (R : ENNReal)) := fun m ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h0 : μ (act (h + 1) ∩ {ω | (st h ω).2.1 = 0}) = 0 :=
            measure_mono_null
              (t := {ω | ¬ (ω ∈ act h → 0 < (st h ω).2.1 ∧ (st h ω).1 < (st h ω).2.1)})
              (fun ω ⟨h1, hm0⟩ hg ↦ by
                have := (hg (hact_sub h1)).1; change (st h ω).2.1 = 0 at hm0; omega)
              (ae_iff.mp hI_h.1)
          simp [h0]
        · let Mw := A ^ expandSteps A N R m * m; let q := Mw / N
          have hspec := expandSteps_spec (R := R) hA hN hm
          have hIco : (act (h + 1) ∩ {ω | (st h ω).2.1 = m} : Set Ω) =ᵐ[μ]
              act h ∩ {ω | (st h ω).2.1 = m ∧ (ew h ω).1 ∈ Finset.Ico (q * N) Mw} := by
            filter_upwards [hI_h.1, hae_dig] with ω hω1 hω2
            simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_Ico]
            refine ⟨fun ⟨h1, hm0⟩ ↦ ?_, fun ⟨h0, hm0, hge, _⟩ ↦ ?_⟩
            · obtain ⟨h0, hge⟩ := hact1_iff.mp h1; rw [expandState_snd_eq hm0] at hge
              exact ⟨h0, hm0, not_lt.mp hge, expandState_fst_lt hm0 (hm0 ▸ (hω1 h0).2) (hω2 h0)⟩
            · exact ⟨hact1_iff.mpr ⟨h0, by rw [expandState_snd_eq hm0]; exact not_lt.mpr hge⟩, hm0⟩
          have hdiv_le : ((Mw - q * N : ℕ) : ENNReal) / (Mw : ENNReal) ≤ 1 / (R : ENNReal) := by
            have hMw_pos : 0 < Mw := Nat.mul_pos (pow_pos hApos _) hm
            have hs_eq : Mw - q * N = Mw % N := by
              have h1 := Nat.div_add_mod Mw N; have h2 : q * N = N * q := Nat.mul_comm q N
              dsimp only [q] at h2 ⊢; omega
            rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hMw_pos.ne'))
                (Or.inl (ENNReal.natCast_ne_top Mw)),
              one_div, mul_comm (R : ENNReal)⁻¹, ← div_eq_mul_inv,
              ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
                (Or.inl (ENNReal.natCast_ne_top R))]
            exact_mod_cast (show (Mw - q * N) * R ≤ Mw by rw [hs_eq]; exact le_of_lt hspec)
          rw [measure_congr hIco,
            measure_expand_finset_eq hA hZ hM hU_meas hI_h hm (Finset.Ico (q * N) Mw)
              (fun _ hw ↦ (Finset.mem_Ico.mp hw).2), Nat.card_Ico, mul_comm]
          exact mul_le_mul_right hdiv_le _
      calc μ (act (h + 1))
        _ = ∑' m : ℕ, μ (act (h + 1) ∩ {ω | (st h ω).2.1 = m}) :=
          measure_eq_tsum_fiber (measurableSet_drawActive hZ hM hU_meas (h + 1)) (hMs_m h)
        _ ≤ ∑' m : ℕ, μ (act h ∩ {ω | (st h ω).2.1 = m}) * (1 / (R : ENNReal)) :=
          tsum_le_tsum hslice_le
        _ = μ (act h) * (1 / (R : ENNReal)) := by
          rw [ENNReal.tsum_mul_right,
            ← measure_eq_tsum_fiber (measurableSet_drawActive hZ hM hU_meas h) (hMs_m h)]
        _ ≤ (1 / (R : ENNReal)) ^ (h + 1) := by rw [pow_succ]; gcongr
    exact ⟨⟨hae_succ, hinv_succ⟩, hbound_succ⟩

/-- Almost-sure termination of Algorithm 1 under the input contract ($A \ge 2$, $N \ge 1$,
$R \ge 2$). -/
theorem ae_drawTerminates {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZMY : IsUniformStateIndep μ Z M Y)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hY : Measurable Y) (hU_meas : Measurable U) :
    ∀ᵐ ω ∂μ, drawTerminates A N R (Z ω) (M ω) (U ω) := by
  rw [ae_iff, show {ω | ¬ drawTerminates A N R (Z ω) (M ω) (U ω)} =
      ⋂ h : ℕ, drawActive A N R Z M U h by
    ext ω; simp only [mem_ofPred_eq, drawTerminates_iff, not_exists, mem_iInter, drawActive_def]
    refine ⟨fun h n ↦ ?_, fun h n hl ↦ ?_⟩
    · cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) n with
      | inl _ => exact (h n (by simp [hst])).elim | inr _ => rfl
    · have hr := h n; cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) n <;> simp_all]
  have hlt1 : (1 / (R : ENNReal)) < 1 := by
    rw [one_div]; exact ENNReal.inv_lt_one.mpr (by exact_mod_cast (show 1 < R by omega))
  exact le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1)
    (Filter.Eventually.of_forall fun h ↦ (measure_mono (iInter_subset _ h)).trans
      (drawLoop_invariant hA hN hR hZMY hU hIndep hZ hM hY hU_meas h).2)) zero_le

/-- Joint factored law of Algorithm 1 output $(X, Z', M', U_{\mathrm{out}})$ and external variable
$Y$. -/
theorem boundedDraw_joint_measure {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZMY : IsUniformStateIndep μ Z M Y)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hY : Measurable Y) (hU_meas : Measurable U) :
    (∀ᵐ ω ∂μ, boundedDrawX A N R (Z ω) (M ω) (U ω) < N ∧
      0 < boundedDrawM A N R (Z ω) (M ω) (U ω) ∧
      boundedDrawZ A N R (Z ω) (M ω) (U ω) < boundedDrawM A N R (Z ω) (M ω) (U ω)) ∧
    ∀ m' : ℕ, 0 < m' → ∀ x < N, ∀ z' < m', ∀ F : Set (ℕ → ℕ), MeasurableSet F →
      ∀ B : Set α, MeasurableSet B →
        μ ({ω | boundedDrawX A N R (Z ω) (M ω) (U ω) = x ∧
            boundedDrawZ A N R (Z ω) (M ω) (U ω) = z' ∧
            boundedDrawM A N R (Z ω) (M ω) (U ω) = m'} ∩
            {ω | boundedDrawStream A N R (Z ω) (M ω) (U ω) ∈ F} ∩ Y ⁻¹' B) =
          (1 / (N : ENNReal)) *
            (μ {ω | boundedDrawM A N R (Z ω) (M ω) (U ω) = m'} / (m' : ENNReal)) *
            streamMeasure A F * μ (Y ⁻¹' B) := by
  have hApos : 0 < A := by omega
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hApos
  have hterm := ae_drawTerminates hA hN hR hZMY hU hIndep hZ hM hY hU_meas
  have hinv_all := fun h ↦ (drawLoop_invariant hA hN hR hZMY hU hIndep hZ hM hY hU_meas h).1
  let act := drawActive A N R Z M U
  let st (k : ℕ) (ω : Ω) := drawState A N R (Z ω) (M ω) (U ω) k
  let ew (k : ℕ) (ω : Ω) := expandState A N R (Z ω) (M ω) (U ω) k
  let Xo (ω : Ω) := boundedDrawX A N R (Z ω) (M ω) (U ω)
  let Zo (ω : Ω) := boundedDrawZ A N R (Z ω) (M ω) (U ω)
  let Mo (ω : Ω) := boundedDrawM A N R (Z ω) (M ω) (U ω)
  let Uo (ω : Ω) := boundedDrawStream A N R (Z ω) (M ω) (U ω)
  have haccept : ∀ {h ω}, drawStopStep A N R (Z ω) (M ω) (U ω) = h + 1 →
      ω ∈ act h ∧ (ew h ω).1 < ((ew h ω).2.1 / N) * N ∧
        drawOutput A N R (Z ω) (M ω) (U ω) =
          ((ew h ω).1 % N, (ew h ω).1 / N, (ew h ω).2.1 / N, (ew h ω).2.2) := by
    intro h ω hstep; obtain ⟨hr, hl⟩ := drawStopStep_eq_succ_iff.mp hstep
    have hst : drawLoopState A N R (Z ω) (M ω) (U ω) (h + 1) =
        drawAttempt A N R (st h ω).1 (st h ω).2.1 (st h ω).2.2 := by
      rw [drawLoopState_succ, drawLoopState_eq_inr_of_active hr]
    by_cases hacc : (ew h ω).1 < ((ew h ω).2.1 / N) * N
    · exact ⟨hr, hacc, drawOutput_eq_of_acceptAt hr (hst.trans (drawAttempt_eq_inl hacc))⟩
    · have hst1 := hst.trans (drawAttempt_eq_inr hacc); rw [hst1] at hl; simp at hl
  have hae_out : ∀ᵐ ω ∂μ, Xo ω < N ∧ 0 < Mo ω ∧ Zo ω < Mo ω := by
    filter_upwards [hterm, ae_all_iff.mpr fun h ↦ (hinv_all h).1] with ω hωt hωa
    have hpos := (drawLoopState_stopStep_of_terminates hωt).1
    set h := drawStopStep A N R (Z ω) (M ω) (U ω) - 1
    obtain ⟨hr, hacc, hout⟩ :=
      haccept (show drawStopStep A N R (Z ω) (M ω) (U ω) = h + 1 by omega)
    have hm_pos : 0 < (st h ω).2.1 := (hωa h hr).1
    have hspec := expandSteps_spec (R := R) hA hN hm_pos
    have hq_pos : 0 < (ew h ω).2.1 / N := by
      rw [expandState_snd_eq rfl]; set Mw := A ^ expandSteps A N R (st h ω).2.1 * (st h ω).2.1
      have hdiv := Nat.div_add_mod Mw N
      have hMw_pos : 0 < Mw := Nat.mul_pos (pow_pos hApos _) hm_pos
      by_contra hq0; rw [Nat.eq_zero_of_not_pos hq0, mul_zero, zero_add] at hdiv
      rw [hdiv] at hspec; have := Nat.mul_le_mul_left Mw hR; omega
    simp only [Xo, Zo, Mo, boundedDrawX_eq, boundedDrawZ_eq, boundedDrawM_eq, hout]
    exact ⟨Nat.mod_lt _ hN, hq_pos, (Nat.div_lt_iff_lt_mul hN).mpr hacc⟩
  refine ⟨hae_out, fun m' hm' ↦ ?_⟩
  let quotM (m : ℕ) := (A ^ expandSteps A N R m * m) / N
  let C : ENNReal := ∑' p : ℕ × ℕ, if 0 < p.2 ∧ quotM p.2 = m' then
    μ (act p.1 ∩ {ω | (st p.1 ω).2.1 = p.2}) / ((A ^ expandSteps A N R p.2 * p.2 : ℕ) : ENNReal)
  else 0
  have hfactor : ∀ x < N, ∀ z' < m', ∀ F : Set (ℕ → ℕ), MeasurableSet F →
      ∀ B : Set α, MeasurableSet B →
        μ ({ω | Xo ω = x ∧ Zo ω = z' ∧ Mo ω = m'} ∩ {ω | Uo ω ∈ F} ∩ Y ⁻¹' B) =
          C * streamMeasure A F * μ (Y ⁻¹' B) := by
    intro x hx z' hz' F hF B hB
    set S : Set Ω := {ω | Xo ω = x ∧ Zo ω = z' ∧ Mo ω = m'} ∩ {ω | Uo ω ∈ F} ∩ Y ⁻¹' B
    let sl (p : ℕ × ℕ) : Set Ω :=
      S ∩ {ω | drawStopStep A N R (Z ω) (M ω) (U ω) = p.1 + 1 ∧ (st p.1 ω).2.1 = p.2}
    have hS_m : MeasurableSet S :=
      ((((measurable_boundedDrawX hZ hM hU_meas) (measurableSet_singleton _)).inter
        (((measurable_boundedDrawZ hZ hM hU_meas) (measurableSet_singleton _)).inter
          ((measurable_boundedDrawM hZ hM hU_meas) (measurableSet_singleton _)))).inter
        ((measurable_boundedDrawStream hZ hM hU_meas) hF)).inter (hY hB)
    have hpart_ae : S =ᵐ[μ] ⋃ p : ℕ × ℕ, sl p := by
      filter_upwards [hterm] with ω hωt
      simp only [mem_iUnion, sl, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hS ↦ let hpos := (drawLoopState_stopStep_of_terminates hωt).1
          ⟨(drawStopStep A N R (Z ω) (M ω) (U ω) - 1,
            (st (drawStopStep A N R (Z ω) (M ω) (U ω) - 1) ω).2.1), hS, by omega, rfl⟩,
        fun ⟨_, hS, _⟩ ↦ hS⟩
    rw [measure_congr hpart_ae, measure_iUnion (f := sl)
      (fun p₁ p₂ hne ↦ Set.disjoint_iff.mpr fun ω ⟨⟨_, hs₁, hm₁⟩, ⟨_, hs₂, hm₂⟩⟩ ↦ by
        have h1 : p₁.1 = p₂.1 := by omega
        rw [h1] at hm₁; exact hne (Prod.ext h1 (hm₁.symm.trans hm₂)))
      (fun p ↦ hS_m.inter ((((measurable_drawStopStep A N R).comp
        (hZ.prodMk (hM.prodMk hU_meas))) (measurableSet_singleton _)).inter
        (((measurable_fst.comp measurable_snd).comp (measurable_drawState hZ hM hU_meas p.1))
          (measurableSet_singleton _))))]
    have hterm_p : ∀ p : ℕ × ℕ, μ (sl p) =
        (if 0 < p.2 ∧ quotM p.2 = m' then
          μ (act p.1 ∩ {ω | (st p.1 ω).2.1 = p.2}) /
            ((A ^ expandSteps A N R p.2 * p.2 : ℕ) : ENNReal)
        else 0) * streamMeasure A F * μ (Y ⁻¹' B) := fun ⟨h, m⟩ ↦ by
      by_cases hmc : 0 < m ∧ quotM m = m'
      · simp only [hmc, and_self, ↓reduceIte]; rcases hmc with ⟨hm_pos, hquot⟩
        let Mw := A ^ expandSteps A N R m * m; let w := N * z' + x
        have hw_qN : w < (Mw / N) * N := by
          have := Nat.mul_le_mul_right N
            (show z' + 1 ≤ Mw / N by dsimp only [Mw, quotM] at hquot ⊢; omega)
          rw [add_mul, one_mul, mul_comm z' N] at this; dsimp only [w]; omega
        have hae_sl : (sl (h, m) : Set Ω) =ᵐ[μ]
            act h ∩ {ω | (st h ω).2.1 = m ∧ (ew h ω).1 = w} ∩
              {ω | (ew h ω).2.2 ∈ F} ∩ Y ⁻¹' B := by
          filter_upwards with ω
          simp only [sl, S, mem_inter_iff, mem_ofPred_eq, mem_preimage]
          refine ⟨fun ⟨⟨⟨⟨hx_eq, hz_eq, _⟩, hF_mem⟩, hB_mem⟩, hstep, hm0⟩ ↦ ?_,
            fun ⟨⟨⟨h0, hm0, hw0⟩, hF0⟩, hB0⟩ ↦ ?_⟩
          · obtain ⟨hr, _, hout⟩ := haccept hstep
            simp only [Xo, Zo, Uo, boundedDrawX_eq, boundedDrawZ_eq, boundedDrawStream_eq, hout]
              at hx_eq hz_eq hF_mem
            have hdm := Nat.div_add_mod (ew h ω).1 N
            rw [hz_eq, hx_eq] at hdm; exact ⟨⟨⟨hr, hm0, hdm.symm⟩, hF_mem⟩, hB_mem⟩
          · have hMw_eq : (ew h ω).2.1 = Mw := expandState_snd_eq hm0
            have hacc : (ew h ω).1 < ((ew h ω).2.1 / N) * N := by rwa [hw0, hMw_eq]
            have hst1 : drawLoopState A N R (Z ω) (M ω) (U ω) (h + 1) =
                Sum.inl (w % N, w / N, Mw / N, (ew h ω).2.2) := by
              rw [drawLoopState_succ, drawLoopState_eq_inr_of_active h0]; dsimp only
              rw [drawAttempt_eq_inl hacc]; dsimp only [ew, expandState] at hw0 hMw_eq ⊢
              rw [hw0, hMw_eq]
            have hout := drawOutput_eq_of_acceptAt h0 hst1
            refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, hB0⟩,
              drawStopStep_eq_succ_iff.mpr ⟨h0, by rw [hst1]; rfl⟩, hm0⟩
            · simp only [Xo, boundedDrawX_eq, hout, w, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
            · simp only [Zo, boundedDrawZ_eq, hout, w, Nat.mul_add_div hN, Nat.div_eq_of_lt hx,
                add_zero]
            · simp only [Mo, boundedDrawM_eq, hout]; exact hquot
            · simpa [Uo, boundedDrawStream_eq, hout] using hF0
        rw [measure_congr hae_sl]
        exact expand_step_measure hA (hinv_all h) hm_pos
          (lt_of_lt_of_le hw_qN (Nat.div_mul_le_self Mw N)) hF hB
      · simp only [hmc, ↓reduceIte, zero_mul]
        exact measure_mono_null
          (t := {ω | ¬ (ω ∈ act h → 0 < (st h ω).2.1 ∧ (st h ω).1 < (st h ω).2.1)})
          (fun ω ⟨⟨⟨⟨_, _, hm_eq⟩, _⟩, _⟩, hstep, hm0⟩ hg ↦ by
            dsimp only at hm0; obtain ⟨hr, _, hout⟩ := haccept hstep
            simp only [Mo, boundedDrawM_eq, hout] at hm_eq
            rw [expandState_snd_eq hm0] at hm_eq; exact hmc ⟨hm0 ▸ (hg hr).1, hm_eq⟩)
          (ae_iff.mp (hinv_all h).1)
    simp_rw [hterm_p, ENNReal.tsum_mul_right]; rfl
  have hC_eq : C = (1 / (N : ENNReal)) * (μ {ω | Mo ω = m'} / (m' : ENNReal)) := by
    have hm_sum := measure_eq_card_mul_of_ae_biUnion (μ := μ)
      (I := Finset.range N ×ˢ Finset.range m') (S := {ω | Mo ω = m'})
      (f := fun p ↦ {ω | Xo ω = p.1 ∧ Zo ω = p.2 ∧ Mo ω = m'} ∩
        {ω | Uo ω ∈ (univ : Set (ℕ → ℕ))} ∩ Y ⁻¹' univ)
      (by filter_upwards [hae_out] with ω ⟨hx, _, hz⟩
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_product, Finset.mem_range,
            mem_inter_iff, mem_univ, preimage_univ, and_true]
          exact ⟨fun hm_eq ↦ ⟨(Xo ω, Zo ω), by simp [hx, hm_eq, hm_eq ▸ hz]⟩,
            fun ⟨_, _, _, _, hm_eq⟩ ↦ hm_eq⟩)
      (fun _ _ _ _ hne ↦ Set.disjoint_iff.mpr fun ω hω ↦ by
        rcases hω with ⟨⟨⟨⟨hx₁, hz₁, _⟩, _⟩, _⟩, ⟨⟨⟨hx₂, hz₂, _⟩, _⟩, _⟩⟩
        exact hne (Prod.ext (hx₁.symm.trans hx₂) (hz₁.symm.trans hz₂)))
      (fun _ _ ↦ ((((measurable_boundedDrawX hZ hM hU_meas) (measurableSet_singleton _)).inter
        (((measurable_boundedDrawZ hZ hM hU_meas) (measurableSet_singleton _)).inter
          ((measurable_boundedDrawM hZ hM hU_meas) (measurableSet_singleton _)))).inter
        MeasurableSet.univ).inter MeasurableSet.univ)
      (fun p hp ↦ by
        simpa using hfactor p.1 (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
          p.2 (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
          univ MeasurableSet.univ univ MeasurableSet.univ)
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul] at hm_sum
    have hN1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)
    have hm1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm'.ne') (ENNReal.natCast_ne_top m')
    rw [hm_sum, one_div, div_eq_mul_inv]
    calc C = C * ((N : ENNReal) * (N : ENNReal)⁻¹) * ((m' : ENNReal) * (m' : ENNReal)⁻¹) := by
          rw [hN1, hm1, mul_one, mul_one]
      _ = (N : ENNReal)⁻¹ * ((N : ENNReal) * (m' : ENNReal) * C * (m' : ENNReal)⁻¹) := by ring
  intro x hx z' hz' F hF B hB; rw [hfactor x hx z' hz' F hF B hB, hC_eq]

/-- Full composable bounded-draw contract (Proposition 2 extended with residual stream law and
independence). -/
theorem boundedDraw_contract {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZMY : IsUniformStateIndep μ Z M Y)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hY : Measurable Y) (hU_meas : Measurable U) :
    (∀ᵐ ω ∂μ, drawTerminates A N R (Z ω) (M ω) (U ω)) ∧
    IsUniformState μ (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) (fun _ ↦ N) ∧
    IndepFun (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) Y μ ∧
    IsUniformStateIndep μ
      (fun ω ↦ boundedDrawZ A N R (Z ω) (M ω) (U ω))
      (fun ω ↦ boundedDrawM A N R (Z ω) (M ω) (U ω))
      (fun ω ↦ (boundedDrawX A N R (Z ω) (M ω) (U ω), Y ω)) ∧
    IsUniformDigitStream μ A (fun ω ↦ boundedDrawStream A N R (Z ω) (M ω) (U ω)) ∧
    IndepFun
      (fun ω ↦ ((boundedDrawZ A N R (Z ω) (M ω) (U ω), boundedDrawM A N R (Z ω) (M ω) (U ω)),
        (boundedDrawX A N R (Z ω) (M ω) (U ω), Y ω)))
      (fun ω ↦ boundedDrawStream A N R (Z ω) (M ω) (U ω)) μ := by
  have hApos : 0 < A := by omega
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hApos
  have hterm := ae_drawTerminates hA hN hR hZMY hU hIndep hZ hM hY hU_meas
  obtain ⟨hae, hjoint⟩ := boundedDraw_joint_measure hA hN hR hZMY hU hIndep hZ hM hY hU_meas
  have hXm := measurable_boundedDrawX (A := A) (N := N) (R := R) hZ hM hU_meas
  have hZm := measurable_boundedDrawZ (A := A) (N := N) (R := R) hZ hM hU_meas
  have hMm := measurable_boundedDrawM (A := A) (N := N) (R := R) hZ hM hU_meas
  have hUm := measurable_boundedDrawStream (A := A) (N := N) (R := R) hZ hM hU_meas
  have hjoint_noF : ∀ m' : ℕ, 0 < m' → ∀ x < N, ∀ z' < m', ∀ B : Set α, MeasurableSet B →
      μ ({ω | boundedDrawX A N R (Z ω) (M ω) (U ω) = x ∧
          boundedDrawZ A N R (Z ω) (M ω) (U ω) = z' ∧
          boundedDrawM A N R (Z ω) (M ω) (U ω) = m'} ∩ Y ⁻¹' B) =
        (1 / (N : ENNReal)) *
          (μ {ω | boundedDrawM A N R (Z ω) (M ω) (U ω) = m'} / (m' : ENNReal)) * μ (Y ⁻¹' B) :=
    fun m' hm' x hx z' hz' B hB ↦ by
      simpa using hjoint m' hm' x hx z' hz' univ MeasurableSet.univ B hB
  obtain ⟨hX_unif, hXY_indep, hZ'M'_indep⟩ :=
    boundedDraw_contract_of_conditional hN hae hjoint_noF hXm hZm hMm hY
  let W : Ω → (ℕ × ℕ) × (ℕ × α) := fun ω ↦
    ((boundedDrawZ A N R (Z ω) (M ω) (U ω), boundedDrawM A N R (Z ω) (M ω) (U ω)),
      (boundedDrawX A N R (Z ω) (M ω) (U ω), Y ω))
  let U' : Ω → ℕ → ℕ := fun ω ↦ boundedDrawStream A N R (Z ω) (M ω) (U ω)
  have hWU_factor : ∀ (E : Set ((ℕ × ℕ) × (ℕ × α))) (F : Set (ℕ → ℕ)),
      MeasurableSet E → MeasurableSet F →
        μ (W ⁻¹' E ∩ U' ⁻¹' F) = μ (W ⁻¹' E) * streamMeasure A F := fun E F hE hF ↦ by
    let Esl (t : ℕ × ℕ × ℕ) : Set α := {y : α | ((t.2.1, t.2.2), (t.1, y)) ∈ E}
    have hEsl : ∀ t, MeasurableSet (Esl t) := fun t ↦
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hE
    let piece (t : ℕ × ℕ × ℕ) : Set Ω :=
      {ω | boundedDrawX A N R (Z ω) (M ω) (U ω) = t.1 ∧
        boundedDrawZ A N R (Z ω) (M ω) (U ω) = t.2.1 ∧
        boundedDrawM A N R (Z ω) (M ω) (U ω) = t.2.2} ∩ Y ⁻¹' Esl t
    have hWE : W ⁻¹' E = ⋃ t : ℕ × ℕ × ℕ, piece t := by
      ext ω; simp only [mem_preimage, mem_iUnion, piece, Esl, mem_inter_iff, mem_ofPred_eq, W]
      exact ⟨fun h ↦ ⟨(_, _, _), ⟨rfl, rfl, rfl⟩, h⟩,
        fun ⟨_, ⟨h1, h2, h3⟩, h4⟩ ↦ by rwa [← h1, ← h2, ← h3] at h4⟩
    have hdisj : Pairwise fun t₁ t₂ : ℕ × ℕ × ℕ ↦ Disjoint (piece t₁) (piece t₂) :=
      fun _ _ hne ↦ Set.disjoint_iff.mpr fun ω ⟨⟨⟨hx₁, hz₁, hm₁⟩, _⟩, ⟨⟨hx₂, hz₂, hm₂⟩, _⟩⟩ ↦
        hne (Prod.ext (hx₁.symm.trans hx₂) (Prod.ext (hz₁.symm.trans hz₂) (hm₁.symm.trans hm₂)))
    have hmeas_p : ∀ t, MeasurableSet (piece t) := fun t ↦
      ((hXm (measurableSet_singleton _)).inter ((hZm (measurableSet_singleton _)).inter
        (hMm (measurableSet_singleton _)))).inter (hY (hEsl t))
    rw [hWE, iUnion_inter, measure_iUnion (fun _ _ hne ↦ (hdisj hne).mono inter_subset_left
        inter_subset_left) fun t ↦ (hmeas_p t).inter (hUm hF),
      measure_iUnion hdisj hmeas_p, ← ENNReal.tsum_mul_right]
    congr 1; ext t; by_cases ht : t.1 < N ∧ 0 < t.2.2 ∧ t.2.1 < t.2.2
    · rw [show piece t ∩ U' ⁻¹' F = {ω | boundedDrawX A N R (Z ω) (M ω) (U ω) = t.1 ∧
            boundedDrawZ A N R (Z ω) (M ω) (U ω) = t.2.1 ∧
            boundedDrawM A N R (Z ω) (M ω) (U ω) = t.2.2} ∩
          {ω | boundedDrawStream A N R (Z ω) (M ω) (U ω) ∈ F} ∩ Y ⁻¹' Esl t by
        ext ω; simp only [piece, U', mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto,
        hjoint t.2.2 ht.2.1 t.1 ht.1 t.2.1 ht.2.2 F hF (Esl t) (hEsl t),
        hjoint_noF t.2.2 ht.2.1 t.1 ht.1 t.2.1 ht.2.2 (Esl t) (hEsl t), mul_right_comm]
    · have hz : μ (piece t) = 0 :=
        measure_mono_null (t := {ω | ¬ (boundedDrawX A N R (Z ω) (M ω) (U ω) < N ∧
          0 < boundedDrawM A N R (Z ω) (M ω) (U ω) ∧
          boundedDrawZ A N R (Z ω) (M ω) (U ω) < boundedDrawM A N R (Z ω) (M ω) (U ω))})
          (fun ω ⟨⟨h1, h2, h3⟩, _⟩ hg ↦ ht (by rwa [h1, h2, h3] at hg)) (ae_iff.mp hae)
      rw [hz, measure_mono_null inter_subset_left hz, zero_mul]
  have hU'_map : μ.map U' = streamMeasure A := by
    ext F hF; rw [Measure.map_apply hUm hF]
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using
      hWU_factor univ F MeasurableSet.univ hF
  exact ⟨hterm, hX_unif, hXY_indep, hZ'M'_indep,
    isUniformDigitStream_of_map_eq_streamMeasure hApos hUm hU'_map,
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun E F hE hF ↦ by
      rw [hWU_factor E F hE hF, ← Measure.map_apply hUm hF, hU'_map]⟩

/-- Bounded-draw contract stated in the four-clause form matching Proposition 2 verbatim. -/
theorem boundedDraw_contract_paper {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {Y : Ω → α} {U : Ω → ℕ → ℕ}
    {A N R : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZMY : IsUniformStateIndep μ Z M Y)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hY : Measurable Y) (hU_meas : Measurable U) :
    (∀ᵐ ω ∂μ, drawTerminates A N R (Z ω) (M ω) (U ω)) ∧
    IsUniformState μ (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) (fun _ ↦ N) ∧
    IndepFun (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) Y μ ∧
    IsUniformStateIndep μ
      (fun ω ↦ boundedDrawZ A N R (Z ω) (M ω) (U ω))
      (fun ω ↦ boundedDrawM A N R (Z ω) (M ω) (U ω))
      (fun ω ↦ (boundedDrawX A N R (Z ω) (M ω) (U ω), Y ω)) :=
  let ⟨h1, h2, h3, h4, _, _⟩ := boundedDraw_contract hA hN hR hZMY hU hIndep hZ hM hY hU_meas
  ⟨h1, h2, h3, h4⟩

/-! ### Canonical product probability space -/

/-- Canonical sampler probability space $\mathrm{Fin}\, M_0 \times (\mathbb{N} \to \mathbb{N})$
combining an initial uniform state on $[M_0]$ with an independent i.i.d. uniform radix-$A$
source-digit stream. -/
noncomputable def canonSamplerMeasure (M₀ A : ℕ) : Measure (Fin M₀ × (ℕ → ℕ)) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M₀))).prod (streamMeasure A)

/-- Definitional equation for `canonSamplerMeasure`. -/
theorem canonSamplerMeasure_def (M₀ A : ℕ) :
    canonSamplerMeasure M₀ A =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M₀))).prod (streamMeasure A) := by
  rfl

/-- For positive $M_0$ and $A$, `canonSamplerMeasure M₀ A` is a probability measure. -/
theorem isProbabilityMeasure_canonSamplerMeasure {M₀ A : ℕ} (hM₀ : 0 < M₀) (hA : 0 < A) :
    IsProbabilityMeasure (canonSamplerMeasure M₀ A) := by
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M₀))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hA
  rw [canonSamplerMeasure_def]
  infer_instance

end Papers.arxiv_2607_14302

