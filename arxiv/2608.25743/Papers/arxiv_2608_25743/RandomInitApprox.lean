module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.SigmoidGadgets
public import Papers.arxiv_2608_25743.SubnetworkApprox
public import Papers.arxiv_2608_25743.TreeProbing

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random Initialization and Pruning Subnetwork Approximation (`le2`, `le16`)

This module proves Lemma 2 and Lemma 16 from Sections 5.1 and
5.8 of Kohler, Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`):

- **Tree exponent & parameter bridges**: `treeExp`, `treeExp_def`, and bridges from
  `Nat.ceil (Real.logb 2 (p + d)) ≤ L` and `4 * (p + d) ^ 2 ≤ r` to the `le1` thresholds.
- **Lemma 16 (, `le16_approx_and_weight_bound`)**: under scaling
  `A_n = c4 * log n * n^{1/(2p+d*)}` for any `1 ≤ dStar ≤ d`, random uniform initialization and
  independent uniform `r`-subset pruning yield measurable output weights `wStar` approximating
  `m` on `[-α, α]^d` within `c_err * n^{-p/(2p+d*)}` under the width threshold
  `n^{4 * L * r^{L-1} * (d + 1) + 1} ≤ r_n` with squared `ℓ²` norm bound
  `c_w * n^{4 * L * r^{L-1} * (d + 1) + 4} / r_n` outside an event of probability at most
  `n^{c_fail} * exp(-(log n)^2)`.
- **Lemma 2 (, `le2_approx_and_weight_bound`)**: direct specialization `dStar = d`
  of `le16_approx_and_weight_bound`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.1 (, lines 1479–1501, 1591–1879): `le2_approx_and_weight_bound`.
- Section 5.8 (, lines 4696–4799): `treeExp`, `le16_approx_and_weight_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

/-! ### Exponents and Depth/Width Bridges -/

section ExponentsAndBridges

/-- Combined tree-parameter exponent `L * r ^ (L - 1) * (d + 1)`. -/
@[expose] def treeExp (d L r : ℕ) : ℕ := L * r ^ (L - 1) * (d + 1)

lemma treeExp_def (d L r : ℕ) : treeExp d L r = L * r ^ (L - 1) * (d + 1) := rfl

private lemma smoothOrder_lt {p : ℝ} (hp : 0 < p) : (smoothOrder p : ℝ) < p := by
  linarith [smoothOrder_add_smoothFrac p, smoothFrac_pos hp]

/-- Bridge from `⌈log₂(p + d)⌉₊ ≤ L` to `Nat.clog 2 (smoothOrder p + d) ≤ L`. -/
theorem clog_smoothOrder_add_le_of_ceil_logb_le {d L : ℕ} {p : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hL_log : Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L) :
    Nat.clog 2 (smoothOrder p + d) ≤ L := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  have hrpow := Real.rpow_le_rpow_of_exponent_le one_le_two
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hL_log))
  rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hrpow
  have := smoothOrder_lt hp
  exact Nat.cast_le.mp (by push_cast; linarith : ((smoothOrder p + d : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ))

/-- Bridge from `⌈log₂(p + d)⌉₊ ≤ L` and `2 ≤ smoothOrder p + d` to `2 ≤ L`. -/
theorem two_le_of_ceil_logb_le {d L : ℕ} {p : ℝ}
    (hp : 0 < p) (hL_log : Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L)
    (h2 : 2 ≤ smoothOrder p + d) : 2 ≤ L := by
  have := smoothOrder_lt hp
  have h2r : (2 : ℝ) ≤ (smoothOrder p : ℝ) + (d : ℝ) := by exact_mod_cast h2
  have h1_lt : 1 < Real.logb 2 (p + (d : ℝ)) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_lt_logb one_lt_two zero_lt_two (by linarith)
  have hceil : 1 < Nat.ceil (Real.logb 2 (p + (d : ℝ))) := Nat.lt_ceil.mpr (by simpa using h1_lt)
  omega

/-- Bridge from `4 * (p + d) ^ 2 ≤ r` to `4 * (p + d) * (smoothOrder p + d) ≤ r`. -/
theorem four_mul_add_mul_smoothOrder_le {d r : ℕ} {p : ℝ}
    (hp : 0 < p) (hr : 4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ)) :
    4 * (p + (d : ℝ)) * ((smoothOrder p + d : ℕ) : ℝ) ≤ (r : ℝ) := by
  have := smoothOrder_lt hp
  have hqd_le : ((smoothOrder p + d : ℕ) : ℝ) ≤ p + (d : ℝ) := by push_cast; linarith
  exact (mul_le_mul_of_nonneg_left hqd_le (by positivity)).trans
    ((by ring : 4 * (p + (d : ℝ)) * (p + (d : ℝ)) = 4 * (p + (d : ℝ)) ^ 2).le.trans hr)

end ExponentsAndBridges

/-! ### Multi-Copy Sequential Probing, Markov Failure Bound, and Measurable Extraction -/

section MultiCopyProbing

private lemma measurable_of_countable_singleton {α β : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ a : {a : α // f a ∈ s}, {a.1} by ext a; simp]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.singleton a.1

private lemma measurable_compose_finset_gen {ι α δ : Type*} [Finite ι]
    [MeasurableSpace α] [MeasurableSpace δ] (R₁ : α → Bool × Finset ι)
    (R₂ : Finset ι → α → δ) (hm1 : Measurable R₁) (hm2 : ∀ U, Measurable (R₂ U)) :
    Measurable (fun x ↦ R₂ (R₁ x).2 x) := fun s hs ↦ by
  have := Fintype.ofFinite ι; classical
  rw [show (fun x ↦ R₂ (R₁ x).2 x) ⁻¹' s = ⋃ U : Finset ι, {x | (R₁ x).2 = U} ∩ (R₂ U) ⁻¹' s by
    ext x; simp]
  exact MeasurableSet.iUnion fun U ↦ ((measurable_snd.comp hm1) (.singleton U)).inter ((hm2 U) hs)

private lemma measurable_finCons {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {a : Ω → α} {b : Ω → Fin m → α} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z ↦ @Fin.cons m (fun _ ↦ α) (a z) (b z)) :=
  measurable_pi_iff.mpr <| Fin.cases ha fun j ↦ (measurable_pi_apply j).comp hb

private lemma traceSeq_preserves_inv {ι : Type*} {β : ι → Type*}
    (Inv : ℕ → Finset ι → Prop) (hmono : ∀ i j U, i ≤ j → Inv i U → Inv j U) :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ (c : Fin m) U z, Inv c.val U → Inv (c.val + 1) (R c U z).2) →
      ∀ U z, Inv 0 U → Inv m (traceSeq m R U z).2
  | 0, _, _, _, _, hinv0 => by simpa [traceSeq] using hinv0
  | m + 1, R, hstep, U, z, hinv0 => by
    dsimp [traceSeq]; split_ifs
    · exact traceSeq_preserves_inv (fun k U' ↦ Inv (k + 1) U')
        (fun i j U' hij h ↦ hmono (i + 1) (j + 1) U' (by omega) h) m
        (fun c ↦ R c.succ) (fun c ↦ hstep c.succ) (R 0 U z).2 z (hstep 0 U z hinv0)
    · exact hmono 1 (m + 1) (R 0 U z).2 (by omega) (hstep 0 U z hinv0)

private def findFirstOr {ι : Type*} {β : ι → Type*} :
    ∀ m : ℕ, (Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) →
      Finset ι → (∀ i, β i) → ℕ
  | 0, _, _, _ => 0
  | m + 1, R, U, z =>
      if (R 0 U z).1 then 0 else findFirstOr m (fun c ↦ R c.succ) (R 0 U z).2 z + 1

private lemma measurable_findFirstOr {ι : Type*} [Finite ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c U, Measurable (R c U)) → ∀ U, Measurable (findFirstOr m R U)
  | 0, _, _, _ => measurable_const
  | m + 1, R, hmR, U => Measurable.ite ((measurable_fst.comp (hmR 0 U)) (.singleton true))
      measurable_const ((measurable_compose_finset_gen (R 0 U)
        (fun U' ↦ findFirstOr m (fun c ↦ R c.succ) U') (hmR 0 U)
        (measurable_findFirstOr m _ fun c ↦ hmR c.succ)).add measurable_const)

private lemma findFirstOr_witness {ι : Type*} {β : ι → Type*} :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι)
      (U : Finset ι) (z : ∀ i, β i), (traceOr m R U z).1 = true →
      ∃ (hlt : findFirstOr m R U z < m) (V : Finset ι), (R ⟨findFirstOr m R U z, hlt⟩ V z).1 = true
  | 0, _, _, _, h => by simp [traceOr] at h
  | m + 1, R, U, z, h => by
    dsimp [findFirstOr, traceOr] at h ⊢
    by_cases h0 : (R 0 U z).1 = true
    · simp only [h0, ↓reduceIte]; exact ⟨Nat.succ_pos m, U, h0⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hlt, V, hV⟩ := findFirstOr_witness m (fun c ↦ R c.succ) (R 0 U z).2 z h
      exact ⟨Nat.succ_lt_succ hlt, V, hV⟩

private def collectTraceSeq {ι : Type*} {β : ι → Type*} :
    ∀ m : ℕ, (Fin m → Finset ι → (∀ i, β i) → (Bool × Finset ι) × ℕ) →
      Finset ι → (∀ i, β i) → Fin m → ℕ
  | 0, _, _, _ => Fin.elim0
  | m + 1, W, U, z =>
      @Fin.cons m (fun _ ↦ ℕ) (W 0 U z).2 (collectTraceSeq m (fun c ↦ W c.succ) (W 0 U z).1.2 z)

private lemma measurable_collectTraceSeq {ι : Type*} [Finite ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] :
    ∀ (m : ℕ) (W : Fin m → Finset ι → (∀ i, β i) → (Bool × Finset ι) × ℕ),
      (∀ c U, Measurable (W c U)) → ∀ U, Measurable (collectTraceSeq m W U)
  | 0, _, _, _ => measurable_const
  | m + 1, W, hmW, U => measurable_finCons (measurable_snd.comp (hmW 0 U))
      (measurable_compose_finset_gen (fun z ↦ (W 0 U z).1)
        (fun U' ↦ collectTraceSeq m (fun c ↦ W c.succ) U') (measurable_fst.comp (hmW 0 U))
        (measurable_collectTraceSeq m _ fun c ↦ hmW c.succ))

private lemma collectTraceSeq_witness {ι : Type*} {β : ι → Type*} :
    ∀ (m : ℕ) (W : Fin m → Finset ι → (∀ i, β i) → (Bool × Finset ι) × ℕ)
      (U : Finset ι) (z : ∀ i, β i),
      (traceSeq m (fun c V w ↦ (W c V w).1) U z).1 = true →
      ∀ c : Fin m, ∃ V : Finset ι, (W c V z).1.1 = true ∧ collectTraceSeq m W U z c = (W c V z).2
  | 0, _, _, _, _, c => Fin.elim0 c
  | m + 1, W, U, z, h, c => by
    dsimp [traceSeq] at h; dsimp [collectTraceSeq]
    cases h0 : (W 0 U z).1.1 with
    | false => simp [h0] at h
    | true =>
      simp only [h0, ↓reduceIte] at h
      exact Fin.cases ⟨U, h0, rfl⟩
        (collectTraceSeq_witness m (fun c ↦ W c.succ) (W 0 U z).1.2 z h) c

/-- Non-short-circuiting sequential execution of `I` trace-local copy readers. -/
private def runAllCopies {ι : Type*} {β : ι → Type*} :
    ∀ I : ℕ, (Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι) →
      Finset ι → (∀ i, β i) → Finset ι × (Fin I → Bool × Finset ι)
  | 0, _, U, _ => (U, Fin.elim0)
  | I + 1, C, U, z =>
      let res := C 0 U z; let next := runAllCopies I (fun c ↦ C c.succ) res.2 z
      (next.1, @Fin.cons I (fun _ ↦ Bool × Finset ι) (res.1, U) next.2)

private lemma measurable_runAllCopies {ι : Type*} [Finite ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] :
    ∀ (I : ℕ) (C : Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c U, Measurable (C c U)) → ∀ U, Measurable (runAllCopies I C U)
  | 0, _, _, _ => measurable_const
  | I + 1, C, hmC, U =>
    have hnext := measurable_compose_finset_gen (C 0 U)
      (fun U' ↦ runAllCopies I (fun c ↦ C c.succ) U')
      (hmC 0 U) (measurable_runAllCopies I _ fun c ↦ hmC c.succ)
    (measurable_fst.comp hnext).prodMk
      (measurable_finCons ((measurable_fst.comp (hmC 0 U)).prodMk measurable_const)
        (measurable_snd.comp hnext))

private lemma runAllCopies_witness {ι : Type*} {β : ι → Type*} :
    ∀ (I : ℕ) (C : Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι)
      (U : Finset ι) (z : ∀ i, β i) (c : Fin I),
      ((runAllCopies I C U z).2 c).1 = true → (C c ((runAllCopies I C U z).2 c).2 z).1 = true
  | 0, _, _, _, c, _ => Fin.elim0 c
  | I + 1, C, U, z, c, h =>
    Fin.cases (fun h0 ↦ h0)
      (fun j hj ↦ runAllCopies_witness I (fun k ↦ C k.succ) (C 0 U z).2 z j hj) c h

private lemma runAllCopies_traceLocal {ι : Type*} [DecidableEq ι] {β : ι → Type*} :
    ∀ (I : ℕ) (C : Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c, IsPiTraceLocal (C c)) → ∀ U z, U ⊆ (runAllCopies I C U z).1 ∧
        ∀ z', (∀ i ∈ (runAllCopies I C U z).1 \ U, z i = z' i) →
          runAllCopies I C U z' = runAllCopies I C U z
  | 0, _, _, _, _ => ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  | I + 1, C, hC, U, z => by
    dsimp [runAllCopies]; obtain ⟨hU0, hloc0⟩ := hC 0 U z
    obtain ⟨hsub, hloc_ih⟩ := runAllCopies_traceLocal I _ (fun k ↦ hC k.succ) (C 0 U z).2 z
    refine ⟨hU0.trans hsub, fun z' ha ↦ ?_⟩
    rw [hloc0 z' fun i hi ↦ ha i (Finset.mem_sdiff.mpr
        ⟨hsub (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩),
      hloc_ih z' fun i hi ↦ ha i (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hi).1, fun hu ↦ (Finset.mem_sdiff.mp hi).2 (hU0 hu)⟩)]

private lemma runAllCopies_depends_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {I : ℕ} {C : Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hC : ∀ c, IsPiTraceLocal (C c)) (U : Finset ι) (c : Fin I) :
    DependsOnlyOn (Finset.univ \ U) (fun z ↦ ((runAllCopies I C U z).2 c).1 = false) :=
  fun z z' ha ↦ congrArg (fun p ↦ (p.2 c).1 = false)
    ((runAllCopies_traceLocal I C hC U z).2 z' fun i hi ↦
      ha i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩)).symm

private lemma measureReal_pi_seq_compose_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : IsPiTraceLocal R₁) (hm1 : ∀ U, Measurable (R₁ U))
    {U₀ : Finset ι} {K₀ : ℕ} (Inv₁ : Finset ι → Prop)
    (hinv : ∀ z, Inv₁ (R₁ U₀ z).2) (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₀)
    (Q : Finset ι → (∀ i, β i) → Prop)
    (hQ_dep : ∀ U₁, Inv₁ U₁ → U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₀ →
      DependsOnlyOn (Finset.univ \ U₁) (Q U₁))
    (hQ_meas : ∀ U₁, MeasurableSet {z | Q U₁ z}) {q : ℝ}
    (hq : ∀ U₁, Inv₁ U₁ → U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₀ →
      (Measure.pi ν).real {z | Q U₁ z} ≤ q) :
    (Measure.pi ν).real {z | Q (R₁ U₀ z).2 z} ≤ q := by
  classical
  let μ := Measure.pi ν
  let cand := Finset.univ.filter fun p : Bool × Finset ι ↦
    U₀ ⊆ p.2 ∧ p.2.card ≤ U₀.card + K₀ ∧ Inv₁ p.2
  have hmem z : R₁ U₀ z ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (h1 U₀ z).1, hcard1 z, hinv z⟩
  have hpart : {z | Q (R₁ U₀ z).2 z} = ⋃ p ∈ cand, {z | R₁ U₀ z = p ∧ Q p.2 z} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hQ ↦ ⟨R₁ U₀ z, hmem z, rfl, hQ⟩, fun ⟨_, _, hp, hQ⟩ ↦ by rwa [congrArg Prod.snd hp]⟩
  have hpart_univ : (Set.univ : Set (∀ i, β i)) = ⋃ p ∈ cand, {z | R₁ U₀ z = p} := by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, exists_prop, true_iff, Set.mem_ofPred_eq]
    exact ⟨R₁ U₀ z, hmem z, rfl⟩
  have hdisj₁ : Set.PairwiseDisjoint (cand : Set (Bool × Finset ι)) fun p ↦ {z | R₁ U₀ z = p} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisj₂ : Set.PairwiseDisjoint (cand : Set (Bool × Finset ι))
      fun p ↦ {z | R₁ U₀ z = p ∧ Q p.2 z} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ hne (h₁.symm.trans h₂)
  have hsum_univ : ∑ p ∈ cand, μ.real {z | R₁ U₀ z = p} = 1 := by
    rw [← measureReal_biUnion_finset hdisj₁ fun p _ ↦ (hm1 U₀) (.singleton p), ← hpart_univ,
      probReal_univ]
  have hsplit p (hp : p ∈ cand) : μ.real {z | R₁ U₀ z = p ∧ Q p.2 z} =
      μ.real {z | R₁ U₀ z = p} * μ.real {z | Q p.2 z} := by
    have hm := (Finset.mem_filter.mp hp).2
    exact dependsOnlyOn_measureReal_and_of_disjoint ν
      (Finset.disjoint_left.mpr fun i h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1)
      (isPiTraceLocal_depends_eq h1 U₀ p.2 p.1) (hQ_dep p.2 hm.2.2 hm.1 hm.2.1)
      ((hm1 U₀) (.singleton p)) (hQ_meas p.2)
  change μ.real {z | Q (R₁ U₀ z).2 z} ≤ q
  rw [hpart, measureReal_biUnion_finset hdisj₂
    fun p _ ↦ ((hm1 U₀) (.singleton p)).inter (hQ_meas p.2)]
  calc ∑ p ∈ cand, μ.real {z | R₁ U₀ z = p ∧ Q p.2 z}
      = ∑ p ∈ cand, μ.real {z | R₁ U₀ z = p} * μ.real {z | Q p.2 z} := Finset.sum_congr rfl hsplit
    _ ≤ ∑ p ∈ cand, μ.real {z | R₁ U₀ z = p} * q := Finset.sum_le_sum fun p hp ↦ by
        have hm := (Finset.mem_filter.mp hp).2
        exact mul_le_mul_of_nonneg_left (hq p.2 hm.2.2 hm.1 hm.2.1) measureReal_nonneg
    _ = (∑ p ∈ cand, μ.real {z | R₁ U₀ z = p}) * q := (Finset.sum_mul _ _ _).symm
    _ = q := by rw [hsum_univ, one_mul]

private lemma measureReal_pi_runAllCopies_coord_fail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (I : ℕ) (C : Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι)
      (K : Fin I → ℕ) (q : ℝ) (Inv : ℕ → Finset ι → Prop),
      (∀ c, IsPiTraceLocal (C c)) → (∀ c U, Measurable (C c U)) →
      (∀ c U z, (C c U z).2.card ≤ U.card + K c) →
      (∀ (c : Fin I) U z, Inv c.val U → Inv (c.val + 1) (C c U z).2) →
      ∀ (U₀ : Finset ι) (B : ℕ), Inv 0 U₀ →
      (∀ (c : Fin I) (U : Finset ι), Inv c.val U → U₀ ⊆ U →
        U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        (Measure.pi ν).real {z | (C c U z).1 = false} ≤ q) →
      U₀.card ≤ B → ∀ c : Fin I,
      (Measure.pi ν).real {z | ((runAllCopies I C U₀ z).2 c).1 = false} ≤ q
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, c => Fin.elim0 c
  | I + 1, C, K, q, Inv, hloc, hmC, hcard, hstep, U₀, B, hinv0, hq_bd, hU₀B, c => by
    cases c using Fin.cases with
    | zero => exact hq_bd 0 U₀ hinv0 Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    | succ c' =>
      let Q U₁ z := ((runAllCopies I (fun k : Fin I ↦ C k.succ) U₁ z).2 c').1 = false
      refine measureReal_pi_seq_compose_le ν (hloc 0) (hmC 0) (Inv 1) (fun z ↦ hstep 0 U₀ z hinv0)
        (hcard 0 U₀) Q (fun U₁ _ _ _ ↦ runAllCopies_depends_outside (fun k ↦ hloc k.succ) U₁ c')
        (fun U₁ ↦ (measurable_fst.comp ((measurable_pi_apply c').comp
          (measurable_snd.comp (measurable_runAllCopies I _ (fun k ↦ hmC k.succ) U₁))))
          (.singleton false))
        fun U₁ hinv1 hU1 hUc ↦ measureReal_pi_runAllCopies_coord_fail_le ν I _ (fun k ↦ K k.succ) q
          (fun k U ↦ Inv (k + 1) U) (fun k ↦ hloc k.succ) (fun k ↦ hmC k.succ)
          (fun k ↦ hcard k.succ) (fun k ↦ hstep k.succ) U₁ (B + K 0) hinv1
          (fun k U hInvU hsubU hkCard ↦ hq_bd k.succ U hInvU (hU1.trans hsubU) (by
            have hshift : ∑ j : Fin k.succ.val, K ⟨j.val, by omega⟩ =
                K 0 + ∑ j : Fin k.val, K (⟨j.val, by omega⟩ : Fin I).succ :=
              (Fin.sum_univ_succ fun j : Fin (k.val + 1) ↦ K ⟨j.val, by omega⟩).trans (by congr 1)
            omega)) (by omega) c'

private lemma integrable_sum_and_integral_eq {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ ∧
      ∫ ω, (∑ a ∈ s, f a ω) ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨his, hint⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω ↦ ∑ b ∈ insert a s, f b ω) = f a + fun ω ↦ ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    refine ⟨heq ▸ hfa.add his, ?_⟩
    simp_rw [Finset.sum_insert ha]; exact (integral_add hfa his).trans (by rw [hint])

private lemma measureReal_pi_runAllCopies_failCount_ge_le {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (I : ℕ) (hI : 1 ≤ I) (C : Fin I → Finset ι → (∀ i, β i) → Bool × Finset ι)
    (U₀ : Finset ι) (hmeas : ∀ c U, Measurable (C c U)) {q : ℝ} (hq_nn : 0 ≤ q)
    (hcoord : ∀ c : Fin I,
      (Measure.pi ν).real {z | ((runAllCopies I C U₀ z).2 c).1 = false} ≤ q) :
    (Measure.pi ν).real {z | (I + 1) / 2 ≤
      (Finset.univ.filter fun c : Fin I ↦ ((runAllCopies I C U₀ z).2 c).1 = false).card} ≤
        2 * q := by
  let μ := Measure.pi ν; let K : ℕ := (I + 1) / 2
  let failSet (c : Fin I) : Set (∀ i, β i) := {z | ((runAllCopies I C U₀ z).2 c).1 = false}
  let failCount (z : ∀ i, β i) : ℕ :=
    (Finset.univ.filter fun c : Fin I ↦ ((runAllCopies I C U₀ z).2 c).1 = false).card
  have hm_all := measurable_runAllCopies I C hmeas U₀
  have hm_c : ∀ c : Fin I, MeasurableSet (failSet c) := fun c ↦
    (measurable_fst.comp ((measurable_pi_apply c).comp (measurable_snd.comp hm_all)))
      (.singleton false)
  have hm_big : MeasurableSet {z | K ≤ failCount z} :=
    ((measurable_of_countable_singleton fun g : Fin I → Bool × Finset ι ↦
        (Finset.univ.filter fun c : Fin I ↦ (g c).1 = false).card).comp
      (measurable_snd.comp hm_all)) measurableSet_Ici
  let lhsFn z := Set.indicator {z | K ≤ failCount z} (fun _ ↦ (K : ℝ)) z
  let rhsFn z := ∑ c : Fin I, Set.indicator (failSet c) (fun _ ↦ (1 : ℝ)) z
  have hpt z : lhsFn z ≤ rhsFn z := by
    have hsum_eq : rhsFn z = (failCount z : ℝ) := by
      simp only [rhsFn, Set.indicator_apply, failSet, failCount, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by
        by_cases hc : ((runAllCopies I C U₀ z).2 c).1 = false <;> simp [hc]
    rw [hsum_eq]; dsimp only [lhsFn]; by_cases hz : K ≤ failCount z
    · rw [Set.indicator_of_mem (by simpa using hz)]; exact_mod_cast hz
    · rw [Set.indicator_of_notMem (by simpa using hz)]; exact Nat.cast_nonneg _
  obtain ⟨hint_rhs, hrhs_eq0⟩ := integrable_sum_and_integral_eq (μ := μ) Finset.univ
    (fun c z ↦ Set.indicator (failSet c) (fun _ ↦ (1 : ℝ)) z)
    (fun c _ ↦ (integrable_const (1 : ℝ)).indicator (hm_c c))
  have hint_le := integral_mono ((integrable_const (K : ℝ)).indicator hm_big) hint_rhs hpt
  rw [show ∫ z, lhsFn z ∂μ = (K : ℝ) * μ.real {z | K ≤ failCount z} by
        simp [lhsFn, integral_indicator_const _ hm_big, mul_comm],
    show ∫ z, rhsFn z ∂μ = ∑ c : Fin I, μ.real (failSet c) by
        dsimp [rhsFn]; rw [hrhs_eq0]; exact Finset.sum_congr rfl fun c _ ↦ by
          rw [integral_indicator_const (1 : ℝ) (hm_c c), smul_eq_mul, mul_one]] at hint_le
  have hIK : (I : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : I ≤ 2 * K)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  exact le_of_mul_le_mul_left (hint_le.trans (((Finset.sum_le_sum fun c _ ↦ hcoord c).trans_eq
    (by simp)).trans ((mul_le_mul_of_nonneg_right hIK hq_nn).trans_eq (by ring)))) hKpos

end MultiCopyProbing

/-! ### Real Growth Helpers, Multi-Tree Probing, Norm and Error Bounds -/

section RandomInitHelpers

private lemma log_le_rpow_div {x θ : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) : Real.log x ≤ x ^ θ / θ :=
  (le_div_iff₀' hθ).mpr ((by linarith [Real.add_one_le_exp (θ * Real.log x)] :
    θ * Real.log x ≤ Real.exp (θ * Real.log x)).trans_eq
    (by rw [mul_comm, ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hx)]))

private lemma nat_ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (Nat.ceil x : ℝ) ≤ 2 * x := by
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]

private lemma mul_add_lt_inj {A b1 a1 b2 a2 : ℕ} (ha1 : a1 < A) (ha2 : a2 < A)
    (h : b1 * A + a1 = b2 * A + a2) : b1 = b2 ∧ a1 = a2 := by
  rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
  · have := Nat.mul_le_mul_right A hlt; rw [Nat.succ_mul] at this; omega
  · exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right A hgt; rw [Nat.succ_mul] at this; omega

private lemma prod_index_lt {I T N : ℕ} (c : Fin I) (u : Fin T) (j : Fin N) :
    (c.val * T + u.val) * N + j.val < I * T * N :=
  calc (c.val * T + u.val) * N + j.val < (c.val * T + u.val) * N + N := Nat.add_lt_add_left j.isLt _
    _ = (c.val * T + u.val + 1) * N := by ring
    _ ≤ ((c.val + 1) * T) * N := Nat.mul_le_mul_right N
        (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left u.isLt _)
    _ ≤ I * T * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right T c.isLt)

private lemma prod_index_inj {T N : ℕ} {c₁ c₂ : ℕ} {u₁ u₂ : Fin T} {j₁ j₂ : Fin N}
    (heq : (c₁ * T + u₁.val) * N + j₁.val = (c₂ * T + u₂.val) * N + j₂.val) :
    c₁ = c₂ ∧ u₁ = u₂ ∧ j₁ = j₂ :=
  let ⟨hcu, hj⟩ := mul_add_lt_inj j₁.isLt j₂.isLt heq
  let ⟨hc, hu⟩ := mul_add_lt_inj u₁.isLt u₂.isLt hcu
  ⟨hc, Fin.ext hu, Fin.ext hj⟩

private lemma card_add_le_of_fin_lt {c N B V K M : ℕ} (hc : c < N)
    (hV : V ≤ B + ∑ _ : Fin c, K) (hM : B + N * K ≤ M) : V + K ≤ M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hV
  have := Nat.mul_le_mul_right K hc; rw [Nat.succ_mul] at this; omega

private lemma sum_sq_indicator_eq_of_inj {α : Type*} (S : Finset α)
    (pos : α → ℕ) (a : α → ℝ) (hpos : ∀ x ∈ S, ∀ y ∈ S, pos x = pos y → x = y) (idx : ℕ) :
    (∑ x ∈ S, if idx = pos x then a x else 0) ^ 2 =
      ∑ x ∈ S, if idx = pos x then (a x) ^ 2 else 0 := by
  by_cases hex : ∃ x₀ ∈ S, idx = pos x₀
  · obtain ⟨x₀, hx₀S, hidx⟩ := hex
    have hz (f : α → ℝ) : ∀ x ∈ S, x ≠ x₀ → (if idx = pos x then f x else 0) = 0 :=
      fun x hx hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hpos x hx x₀ hx₀S (h.symm.trans hidx)) hne
    rw [Finset.sum_eq_single x₀ (hz a) (fun h ↦ absurd hx₀S h),
      Finset.sum_eq_single x₀ (hz _) (fun h ↦ absurd hx₀S h)]
    simp [hidx]
  · simp [Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨x, hx, h⟩ hex]

private lemma measurableSet_isInInitSupport {Ω : Type*} [MeasurableSpace Ω]
    {d L r_n : ℕ} (A B : ℝ) {w0 : Ω → WeightVec d L r_n} (hm : Measurable w0) :
    MeasurableSet {ω | IsInInitSupport A B (w0 ω)} := by
  have hm_e : ∀ e : WeightIdx d L r_n, Measurable (fun ω ↦ w0 ω e) := fun e ↦
    ((continuous_apply e).comp
      (PiLp.continuous_ofLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ))).measurable.comp hm
  rw [show {ω | IsInInitSupport A B (w0 ω)} =
      (⋂ i : Fin r_n, {ω | w0 ω (.outputW i) = 0}) ∩
      (⋂ i : Fin r_n, ⋂ j : Fin d, {ω | w0 ω (.inputW i j) ∈ Set.Icc (-A) A}) ∩
      (⋂ i : Fin r_n, {ω | w0 ω (.inputB i) ∈ Set.Icc (-A) A}) ∩
      (⋂ l : Fin (L - 1), ⋂ i : Fin r_n, ⋂ k : Fin r_n,
        {ω | w0 ω (.hiddenW l i k) ∈ Set.Icc (-B) B}) ∩
      (⋂ l : Fin (L - 1), ⋂ i : Fin r_n, {ω | w0 ω (.hiddenB l i) ∈ Set.Icc (-B) B}) by
    ext ω; simp only [Set.mem_ofPred_eq, isInInitSupport_def, isZeroOutputInit_def,
      Set.mem_inter_iff, Set.mem_iInter, and_assoc]]
  exact ((((MeasurableSet.iInter fun i ↦ (hm_e (.outputW i)) (.singleton 0)).inter
    (.iInter fun i ↦ .iInter fun j ↦ (hm_e (.inputW i j)) measurableSet_Icc)).inter
    (.iInter fun i ↦ (hm_e (.inputB i)) measurableSet_Icc)).inter
    (.iInter fun l ↦ .iInter fun i ↦ .iInter fun k ↦
      (hm_e (.hiddenW l i k)) measurableSet_Icc)).inter
    (.iInter fun l ↦ .iInter fun i ↦ (hm_e (.hiddenB l i)) measurableSet_Icc)

private def multiCopyIdx {T_copy N_n r_n : ℕ} (I_n : ℕ)
    (hU : I_n * T_copy * N_n ≤ r_n) (c : Fin I_n) (u : Fin T_copy) (j : Fin N_n) : Fin r_n :=
  ⟨(c.val * T_copy + u.val) * N_n + j.val, Nat.lt_of_lt_of_le (prod_index_lt c u j) hU⟩

private noncomputable def multiCopyReader {d L r r_n T_copy I_n N_n : ℕ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (eps : ℝ) :
    Fin I_n → Finset (Fin L × Fin r_n) →
      ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) → Bool × Finset (Fin L × Fin r_n) :=
  fun c ↦ traceSeq T_copy (fun u ↦ traceOr N_n
    (fun j ↦ probeTree (L - 1) hL1 (targetTree u) (multiCopyIdx I_n hU c u j) eps))

private noncomputable def multiCopyExtract {d L r r_n T_copy I_n N_n : ℕ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (eps : ℝ) :
    Fin I_n → Finset (Fin L × Fin r_n) →
      ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) → Fin T_copy → ℕ :=
  fun c ↦ collectTraceSeq T_copy fun u V w ↦
    (traceOr N_n (fun j ↦ probeTree (L - 1) hL1 (targetTree u)
        (multiCopyIdx I_n hU c u j) eps) V w,
      findFirstOr N_n (fun j ↦ probeTree (L - 1) hL1 (targetTree u)
        (multiCopyIdx I_n hU c u j) eps) V w)

private noncomputable def wStarOfSurviving {I_n T_copy N_n r_n : ℕ}
    (outW : Fin T_copy → ℝ) (g : Fin I_n → Bool × (Fin T_copy → ℕ)) (idx : Fin r_n) : ℝ :=
  let surv := Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true
  ∑ c ∈ surv, ∑ u : Fin T_copy,
    if idx.val = (c.val * T_copy + u.val) * N_n + (g c).2 u then outW u / (surv.card : ℝ) else 0

private lemma measurable_multiCopyReader {d L r r_n T_copy I_n N_n : ℕ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (eps : ℝ)
    (c : Fin I_n) (U : Finset (Fin L × Fin r_n)) :
    Measurable (multiCopyReader hL1 hU targetTree eps c U) :=
  measurable_traceSeq T_copy _ (fun u V ↦ measurable_traceOr N_n _
    (fun j W ↦ measurable_probeTree (L - 1) hL1 (targetTree u)
      (multiCopyIdx I_n hU c u j) eps W) V) U

private lemma measurable_multiCopyExtract {d L r r_n T_copy I_n N_n : ℕ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (eps : ℝ)
    (c : Fin I_n) (U : Finset (Fin L × Fin r_n)) :
    Measurable (multiCopyExtract hL1 hU targetTree eps c U) :=
  measurable_collectTraceSeq T_copy _ (fun u V ↦ (measurable_traceOr N_n _
    (fun j W ↦ measurable_probeTree (L - 1) hL1 (targetTree u)
      (multiCopyIdx I_n hU c u j) eps W) V).prodMk
    (measurable_findFirstOr N_n _ (fun j W ↦ measurable_probeTree (L - 1) hL1
      (targetTree u) (multiCopyIdx I_n hU c u j) eps W) V)) U

private lemma multiCopy_witness {d L r r_n T_copy I_n N_n : ℕ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (eps : ℝ)
    (z : (p : Fin L × Fin r_n) → NodeData d r_n p.1.val) (c : Fin I_n)
    (htrue_c : ((runAllCopies I_n (multiCopyReader hL1 hU targetTree eps) ∅ z).2 c).1 = true)
    (u : Fin T_copy) :
    let j₀ := multiCopyExtract hL1 hU targetTree eps c
      ((runAllCopies I_n (multiCopyReader hL1 hU targetTree eps) ∅ z).2 c).2 z u
    ∃ (hlt : j₀ < N_n) (V : Finset (Fin L × Fin r_n)),
      (probeTree (L - 1) hL1 (targetTree u)
        (multiCopyIdx I_n hU c u ⟨j₀, hlt⟩) eps V z).1 = true := by
  let tryP (u' : Fin T_copy) (j : Fin N_n) :=
    probeTree (L - 1) hL1 (targetTree u') (multiCopyIdx I_n hU c u' j) eps
  let W u' V w := (traceOr N_n (tryP u') V w, findFirstOr N_n (tryP u') V w)
  obtain ⟨V₁, hV1_true, hV1_eq⟩ := collectTraceSeq_witness T_copy W _ z
    (runAllCopies_witness I_n (multiCopyReader hL1 hU targetTree eps) ∅ z c htrue_c) u
  obtain ⟨hlt, V₂, hV2_true⟩ := findFirstOr_witness N_n (tryP u) V₁ z hV1_true
  have hlt' : multiCopyExtract hL1 hU targetTree eps c
      ((runAllCopies I_n (multiCopyReader hL1 hU targetTree eps) ∅ z).2 c).2 z u < N_n := by
    change collectTraceSeq T_copy W _ z u < N_n; rw [hV1_eq]; exact hlt
  exact ⟨hlt', V₂, by
    rwa [show multiCopyIdx I_n hU c u ⟨_, hlt'⟩ = multiCopyIdx I_n hU c u ⟨_, hlt⟩ from
      congrArg (multiCopyIdx I_n hU c u) (Fin.ext hV1_eq)]⟩

private lemma le16_multiCopy_markov_bound {d L r r_n T_copy I_n N_n P : ℕ}
    {A_n B eps q_exp : ℝ}
    (hL : 1 ≤ L) (hL1 : L - 1 < L) (hr1 : 1 ≤ r) (hr_le : r ≤ r_n)
    (hA : 0 < A_n) (hB : 1 ≤ B) (hBA : B ≤ A_n) (heps0 : 0 ≤ eps) (hepsB : eps ≤ B)
    (hIn1 : 1 ≤ I_n) (hU : I_n * T_copy * N_n ≤ r_n)
    (hUmax_rn : 4 * r * (I_n * T_copy * N_n * (L * r ^ (L - 1))) ≤ r_n)
    (hq_pow : (1 - (eps / (4 * A_n)) ^ P) ^ N_n ≤ q_exp)
    (targetTree : Fin T_copy → TargetTree d r (L - 1))
    (htree_range : ∀ u, (targetTree u).InRange A_n B)
    (hP : ∀ u, activeParamCost (targetTree u) ≤ P) :
    (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A_n B).real
        {z | (I_n + 1) / 2 ≤ (Finset.univ.filter fun c : Fin I_n ↦
          ((runAllCopies I_n (multiCopyReader hL1 hU targetTree eps) ∅ z).2 c).1 = false).card} ≤
      2 * ((T_copy : ℝ) * q_exp) := by
  let K_tree := L * r ^ (L - 1); let U_max := I_n * T_copy * N_n * K_tree
  let q_tree := (eps / (4 * A_n)) ^ P
  let tryP (c : Fin I_n) (u : Fin T_copy) (j : Fin N_n) :=
    probeTree (L - 1) hL1 (targetTree u) (multiCopyIdx I_n hU c u j) eps
  let copyR := multiCopyReader hL1 hU targetTree eps
  let ν p := nodeDataLaw d r_n r (p : Fin L × Fin r_n).1.val A_n B
  have hν_prob : ∀ p, IsProbabilityMeasure (ν p) :=
    fun _ ↦ isProbabilityMeasure_nodeDataLaw hr_le hA (by linarith)
  have hqtree_le1 : q_tree ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [hepsB.trans hBA]))
  have hqexp_nn : 0 ≤ q_exp := (pow_nonneg (sub_nonneg.mpr hqtree_le1) N_n).trans hq_pow
  have hsubDec : Classical.decEq (Fin L × Fin r_n) =
      (inferInstance : DecidableEq (Fin L × Fin r_n)) := Subsingleton.elim _ _
  let InvAt (kb : ℕ) (U : Finset (Fin L × Fin r_n)) : Prop :=
    ∀ k : ℕ, ∀ hk : k < r_n, kb ≤ k → (⟨L - 1, hL1⟩, (⟨k, hk⟩ : Fin r_n)) ∉ U
  have htry_loc c u j := isPiTraceLocal_probeTree (L - 1) hL1 (targetTree u)
    (multiCopyIdx I_n hU c u j) eps
  have htry_meas c u j U := measurable_probeTree (L - 1) hL1 (targetTree u)
    (multiCopyIdx I_n hU c u j) eps U
  have htry_card : ∀ c u j U z, (tryP c u j U z).2.card ≤ U.card + K_tree := fun c u j U z ↦
    (card_probeTree_le (L - 1) hL1 (targetTree u) _ eps U z).trans (Nat.add_le_add_left
      ((treeProbeCard_le hr1 (L - 1)).trans_eq (by rw [Nat.sub_add_cancel hL])) _)
  have htry_step : ∀ (c : Fin I_n) (u : Fin T_copy) (j : Fin N_n) U z,
      InvAt ((c.val * T_copy + u.val) * N_n + j.val) U →
      InvAt (((c.val * T_copy + u.val) * N_n + j.val) + 1) (tryP c u j U z).2 :=
    fun c u j U z hI k' hk' hk_ge hmem ↦ by
      by_cases hU' : (⟨L - 1, hL1⟩, (⟨k', hk'⟩ : Fin r_n)) ∈ U
      · exact hI k' hk' (by omega) hU'
      · have hEq := congrArg Fin.val ((probeTree_trace_layer (L - 1) hL1 (targetTree u)
          (multiCopyIdx I_n hU c u j) eps U z _ (Finset.mem_sdiff.mpr ⟨hmem, hU'⟩)).2 rfl)
        change k' = (c.val * T_copy + u.val) * N_n + j.val at hEq; omega
  have htry_fail : ∀ (c : Fin I_n) (u : Fin T_copy) (j : Fin N_n) U,
      InvAt ((c.val * T_copy + u.val) * N_n + j.val) U → U.card + K_tree ≤ U_max →
      (Measure.pi ν).real {z | (tryP c u j U z).1 = false} ≤ 1 - q_tree := fun c u j U hI hUc ↦ by
    have hge := measureReal_pi_probeTree_root_ge_active hL hr1 hr_le hA (by linarith) hBA heps0
      hepsB (targetTree u) (multiCopyIdx I_n hU c u j) U U_max (htree_range u) hUmax_rn
      (hI _ (multiCopyIdx I_n hU c u j).isLt le_rfl) hUc P (hP u)
    have hm_t : MeasurableSet {z | (tryP c u j U z).1 = true} :=
      (measurable_fst.comp (htry_meas c u j U)) (.singleton true)
    rw [show {z | (tryP c u j U z).1 = false} = ({z | (tryP c u j U z).1 = true})ᶜ by
        ext z; cases (tryP c u j U z).1 <;> simp, measureReal_compl hm_t, probReal_univ]
    exact sub_le_sub_left hge 1
  have htree_step : ∀ (c : Fin I_n) (u : Fin T_copy) U z, InvAt ((c.val * T_copy + u.val) * N_n) U →
      InvAt (((c.val * T_copy + u.val) + 1) * N_n) (traceOr N_n (tryP c u) U z).2 :=
    fun c u U z hI ↦ by
      simpa [Nat.add_mul, Nat.one_mul] using traceOr_preserves_inv
        (fun k V ↦ InvAt ((c.val * T_copy + u.val) * N_n + k) V)
        (fun _ _ V hij hV k' hk' hk2 ↦ hV k' hk' (by omega)) N_n (tryP c u)
        (fun j V w hV ↦ by simpa [Nat.add_assoc] using htry_step c u j V w hV)
        U z (by simpa using hI)
  have htrOr_card : ∀ c u V w, (traceOr N_n (tryP c u) V w).2.card ≤ V.card + N_n * K_tree :=
    fun c u V w ↦ (card_traceOr_le N_n _ (fun _ ↦ K_tree) (htry_card c u) V w).trans (by simp)
  have htree_fail : ∀ (c : Fin I_n) (u : Fin T_copy) U,
      InvAt ((c.val * T_copy + u.val) * N_n) U → U.card + N_n * K_tree ≤ U_max →
      (Measure.pi ν).real {z | (traceOr N_n (tryP c u) U z).1 = false} ≤ q_exp :=
    fun c u U hI hUc ↦ by
      have hloc' : let _ := Classical.decEq (Fin L × Fin r_n)
          ∀ j, IsPiTraceLocal (tryP c u j) := by rw [hsubDec]; exact htry_loc c u
      have hbd := measureReal_pi_traceOr_fail_le_inv ν N_n (tryP c u) (fun _ ↦ K_tree)
        (fun _ ↦ 1 - q_tree) (fun k V ↦ InvAt ((c.val * T_copy + u.val) * N_n + k) V) hloc'
        (htry_meas c u) (htry_card c u) (fun _ ↦ sub_nonneg.mpr hqtree_le1)
        (fun j V w hV ↦ by simpa [Nat.add_assoc] using htry_step c u j V w hV) U U.card
        (by simpa using hI) (fun j V hIV _ hVc ↦ htry_fail c u j V hIV
          (card_add_le_of_fin_lt j.isLt hVc hUc)) le_rfl
      exact ((by simpa using hbd) : (Measure.pi ν).real _ ≤ (1 - q_tree) ^ N_n).trans hq_pow
  have hcopy_meas := measurable_multiCopyReader hL1 hU targetTree eps
  have hcoord := measureReal_pi_runAllCopies_coord_fail_le ν I_n copyR
    (fun _ ↦ T_copy * (N_n * K_tree)) ((T_copy : ℝ) * q_exp) (fun k V ↦ InvAt (k * T_copy * N_n) V)
    (fun c ↦ isPiTraceLocal_traceSeq T_copy _ fun u ↦ isPiTraceLocal_traceOr N_n _ (htry_loc c u))
    hcopy_meas (fun c U z ↦ (card_traceSeq_le T_copy _ (fun _ ↦ N_n * K_tree)
      (htrOr_card c) U z).trans (by simp))
    (fun c U z hI ↦ by
      dsimp [copyR, multiCopyReader]
      simpa [Nat.add_mul, Nat.one_mul] using traceSeq_preserves_inv
        (fun k V ↦ InvAt ((c.val * T_copy + k) * N_n) V)
        (fun _ _ V hij hV k' hk' hk2 ↦
          hV k' hk' ((Nat.mul_le_mul_right N_n (Nat.add_le_add_left hij _)).trans hk2))
        T_copy (fun u ↦ traceOr N_n (tryP c u))
        (fun u V w hV ↦ by simpa [Nat.add_assoc] using htree_step c u V w hV)
        U z (by simpa using hI))
    ∅ 0 (fun _ _ _ ↦ Finset.notMem_empty _)
    (fun c U hIU _ hUc ↦ by
      have hloc' : let _ := Classical.decEq (Fin L × Fin r_n)
          ∀ u, IsPiTraceLocal (traceOr N_n (tryP c u)) := by
        rw [hsubDec]; exact fun u ↦ isPiTraceLocal_traceOr N_n _ (htry_loc c u)
      have hbd := measureReal_pi_traceSeq_fail_le_inv ν T_copy (fun u ↦ traceOr N_n (tryP c u))
        (fun _ ↦ N_n * K_tree) (fun _ ↦ q_exp)
        (fun k V ↦ InvAt ((c.val * T_copy + k) * N_n) V) hloc'
        (fun u V ↦ measurable_traceOr N_n _ (htry_meas c u) V) (htrOr_card c) (fun _ ↦ hqexp_nn)
        (fun u V w hV ↦ by simpa [Nat.add_assoc] using htree_step c u V w hV) U U.card
        (by simpa using hIU) (fun u V hIV _ hVc ↦ htree_fail c u V hIV
          (card_add_le_of_fin_lt u.isLt hVc (card_add_le_of_fin_lt c.isLt hUc
            (le_of_eq (by dsimp [U_max]; ring))))) le_rfl
      dsimp [copyR, multiCopyReader]; simpa using hbd) (by simp)
  exact measureReal_pi_runAllCopies_failCount_ge_le ν I_n hIn1 copyR ∅
    hcopy_meas (by positivity) hcoord

private lemma sum_sq_wStarOfSurviving_le {I_n T_copy N_n r_n : ℕ}
    (hU : I_n * T_copy * N_n ≤ r_n) (hIn_pos : 1 ≤ I_n)
    (outW : Fin T_copy → ℝ) {W_max : ℝ} (hW_max : ∀ u, |outW u| ≤ W_max)
    (g : Fin I_n → Bool × (Fin T_copy → ℕ))
    (hwit : ∀ c, (g c).1 = true → ∀ u : Fin T_copy, (g c).2 u < N_n)
    (hI_le : I_n ≤ 2 * (Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true).card) :
    ∑ idx : Fin r_n, (wStarOfSurviving (N_n := N_n) outW g idx) ^ 2 ≤
      2 * (T_copy : ℝ) * W_max ^ 2 / (I_n : ℝ) := by
  let surv := Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true
  have hS_pos : 1 ≤ surv.card := by
    by_contra h0; rw [Nat.not_le, Nat.lt_one_iff] at h0
    dsimp [surv] at h0; rw [h0, mul_zero] at hI_le; omega
  have hS_rpos : (0 : ℝ) < (surv.card : ℝ) := by exact_mod_cast hS_pos
  let S_cu : Finset (Fin I_n × Fin T_copy) := surv ×ˢ Finset.univ
  let posFn : Fin I_n × Fin T_copy → ℕ :=
    fun cu ↦ (cu.1.val * T_copy + cu.2.val) * N_n + (g cu.1).2 cu.2
  have hlt_cu : ∀ x ∈ S_cu, (g x.1).2 x.2 < N_n := fun ⟨c, u⟩ hx ↦
    hwit c (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2 u
  have hpos_inj : ∀ x ∈ S_cu, ∀ y ∈ S_cu, posFn x = posFn y → x = y :=
    fun ⟨c₁, u₁⟩ hx ⟨c₂, u₂⟩ hy h ↦
      let hinj := prod_index_inj (T := T_copy) (N := N_n) (u₁ := u₁) (u₂ := u₂)
        (j₁ := ⟨_, hlt_cu _ hx⟩) (j₂ := ⟨_, hlt_cu _ hy⟩) h
      Prod.ext (Fin.ext hinj.1) hinj.2.1
  have hpos_lt : ∀ x ∈ S_cu, posFn x < r_n := fun ⟨c, u⟩ hx ↦
    Nat.lt_of_lt_of_le (prod_index_lt c u ⟨(g c).2 u, hlt_cu _ hx⟩) hU
  have hsq_eq : ∀ idx : Fin r_n, (wStarOfSurviving (N_n := N_n) outW g idx) ^ 2 =
      ∑ x ∈ S_cu, if idx.val = posFn x then (outW x.2 / (surv.card : ℝ)) ^ 2 else 0 := fun idx ↦ by
    dsimp [wStarOfSurviving]; rw [← Finset.sum_product']
    exact sum_sq_indicator_eq_of_inj S_cu posFn
      (fun x ↦ outW x.2 / (surv.card : ℝ)) hpos_inj idx.val
  have hsum_single : ∑ x ∈ S_cu, ∑ idx : Fin r_n,
        (if idx.val = posFn x then (outW x.2 / (surv.card : ℝ)) ^ 2 else 0) =
      ∑ x ∈ S_cu, (outW x.2 / (surv.card : ℝ)) ^ 2 := Finset.sum_congr rfl fun x hx ↦
    (Finset.sum_eq_single (⟨posFn x, hpos_lt x hx⟩ : Fin r_n) (fun _ _ hne ↦ by
      simp only [ite_eq_right_iff]; exact fun h ↦ absurd (Fin.ext h) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  simp_rw [hsq_eq]; rw [Finset.sum_comm, hsum_single]
  have hterm_bd : ∀ x ∈ S_cu, (outW x.2 / (surv.card : ℝ)) ^ 2 ≤ (W_max / (surv.card : ℝ)) ^ 2 :=
    fun x _ ↦ by
      have hdiv : |outW x.2 / (surv.card : ℝ)| ≤ W_max / (surv.card : ℝ) := by
        rw [abs_div, abs_of_pos hS_rpos]; exact div_le_div_of_nonneg_right (hW_max x.2) hS_rpos.le
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  have hinv_S : (surv.card : ℝ)⁻¹ ≤ 2 / (I_n : ℝ) := by
    have h2S : (I_n : ℝ) ≤ 2 * (surv.card : ℝ) := by exact_mod_cast hI_le
    rw [inv_eq_one_div, div_le_div_iff₀ hS_rpos (by exact_mod_cast hIn_pos)]; linarith
  calc ∑ x ∈ S_cu, (outW x.2 / (surv.card : ℝ)) ^ 2
      ≤ ∑ _ ∈ S_cu, (W_max / (surv.card : ℝ)) ^ 2 := Finset.sum_le_sum hterm_bd
    _ = (surv.card : ℝ) * (T_copy : ℝ) * (W_max / (surv.card : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
    _ = (T_copy : ℝ) * W_max ^ 2 * (surv.card : ℝ)⁻¹ := by field_simp [hS_rpos.ne']
    _ ≤ (T_copy : ℝ) * W_max ^ 2 * (2 / (I_n : ℝ)) := by gcongr
    _ = 2 * (T_copy : ℝ) * W_max ^ 2 / (I_n : ℝ) := by ring

private lemma sum_wStarOfSurviving_mul_eval_sub_le {d L r r_n T_copy I_n N_n : ℕ}
    {αbar B eps W_max sumSub : ℝ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n) (hrn_pos : 0 < r_n)
    (hαbar : 1 ≤ αbar) (hB1 : 1 ≤ B) (heps : 0 ≤ eps)
    (w0 : WeightVec d L r_n) (mask : PruneMask L r_n)
    (hw_hid : ∀ (l' : Fin (L - 1)) (a k : Fin r_n), |w0 (.hiddenW l' a k)| ≤ B)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (outW : Fin T_copy → ℝ)
    (hW_max : ∀ u, |outW u| ≤ W_max) (g : Fin I_n → Bool × (Fin T_copy → ℕ))
    (hwit : ∀ c : Fin I_n, (g c).1 = true → ∀ u : Fin T_copy,
      ∃ (hlt : (g c).2 u < N_n) (V : Finset (Fin L × Fin r_n)),
        (probeTree (L - 1) hL1 (targetTree u) (multiCopyIdx I_n hU c u ⟨(g c).2 u, hlt⟩)
          eps V (fun p ↦ nodeDataOf w0 mask p)).1 = true)
    (hS_pos : 1 ≤ (Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true).card)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d αbar)
    (hsum_sub : ∑ u : Fin T_copy, outW u * (targetTree u).eval x = sumSub) :
    |∑ idx : Fin r_n, wStarOfSurviving (N_n := N_n) outW g idx *
          evalLayerNet (pruneProj mask w0) (L - 1) idx x - sumSub| ≤
      (T_copy : ℝ) * W_max *
        ((d + 1 : ℝ) * αbar * (2 * (r : ℝ) + 1) ^ (L - 1) * B ^ (L - 1) * eps) := by
  let surv := Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true
  have hS_rpos : (0 : ℝ) < (surv.card : ℝ) := by exact_mod_cast hS_pos
  let S_cu : Finset (Fin I_n × Fin T_copy) := surv ×ˢ Finset.univ
  let posFn : Fin I_n × Fin T_copy → ℕ :=
    fun cu ↦ (cu.1.val * T_copy + cu.2.val) * N_n + (g cu.1).2 cu.2
  have hlt_cu : ∀ p ∈ S_cu, (g p.1).2 p.2 < N_n := fun ⟨c, u⟩ hp ↦
    (hwit c (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 u).choose
  have hpos_lt : ∀ p ∈ S_cu, posFn p < r_n := fun ⟨c, u⟩ hp ↦
    Nat.lt_of_lt_of_le (prod_index_lt c u ⟨(g c).2 u, hlt_cu _ hp⟩) hU
  let idxFn (p : Fin I_n × Fin T_copy) : Fin r_n :=
    if hp : posFn p < r_n then ⟨posFn p, hp⟩ else ⟨0, hrn_pos⟩
  have hidx_val : ∀ p ∈ S_cu, (idxFn p).val = posFn p := fun p hp ↦ by simp [idxFn, hpos_lt p hp]
  have hnet_eq : ∑ idx : Fin r_n, wStarOfSurviving (N_n := N_n) outW g idx *
          evalLayerNet (pruneProj mask w0) (L - 1) idx x =
      ∑ c ∈ surv, ∑ u : Fin T_copy, (outW u / (surv.card : ℝ)) *
        evalLayerNet (pruneProj mask w0) (L - 1) (idxFn (c, u)) x := by
    have hrew : ∑ idx : Fin r_n, wStarOfSurviving (N_n := N_n) outW g idx *
            evalLayerNet (pruneProj mask w0) (L - 1) idx x =
        ∑ idx : Fin r_n, ∑ p ∈ S_cu, if idx.val = posFn p then
          (outW p.2 / (surv.card : ℝ)) * evalLayerNet (pruneProj mask w0) (L - 1) idx x else 0 :=
      Finset.sum_congr rfl fun idx _ ↦ by
        dsimp [wStarOfSurviving]; rw [← Finset.sum_product', Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
    have hsum_single : ∑ p ∈ S_cu, ∑ idx : Fin r_n, (if idx.val = posFn p then
          (outW p.2 / (surv.card : ℝ)) * evalLayerNet (pruneProj mask w0) (L - 1) idx x else 0) =
        ∑ p ∈ S_cu, (outW p.2 / (surv.card : ℝ)) *
          evalLayerNet (pruneProj mask w0) (L - 1) (idxFn p) x :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.sum_eq_single (idxFn p) (fun _ _ hne ↦ by
        simp only [ite_eq_right_iff]
        exact fun h ↦ absurd (Fin.ext (h.trans (hidx_val p hp).symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hidx_val p hp])
    rw [hrew, Finset.sum_comm, hsum_single]; dsimp [S_cu]; rw [Finset.sum_product]
  have hsub_eq : sumSub = ∑ c ∈ surv, ∑ u : Fin T_copy,
      (outW u / (surv.card : ℝ)) * (targetTree u).eval x := by
    rw [Finset.sum_congr rfl fun _ _ ↦ show ∑ u : Fin T_copy,
        (outW u / (surv.card : ℝ)) * (targetTree u).eval x = (surv.card : ℝ)⁻¹ * sumSub by
      rw [← hsum_sub, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring,
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS_rpos.ne', one_mul]
  let C_tree : ℝ := (d + 1 : ℝ) * αbar * (2 * (r : ℝ) + 1) ^ (L - 1) * B ^ (L - 1)
  rw [hnet_eq, hsub_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c hc ↦ ?_).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS_rpos.ne', one_mul]))
  rw [← Finset.sum_sub_distrib]
  have huterm (u : Fin T_copy) : |(outW u / (surv.card : ℝ)) *
          evalLayerNet (pruneProj mask w0) (L - 1) (idxFn (c, u)) x -
        (outW u / (surv.card : ℝ)) * (targetTree u).eval x| ≤
      (surv.card : ℝ)⁻¹ * (W_max * (C_tree * eps)) := by
    obtain ⟨hlt, V, hprobe⟩ := hwit c (Finset.mem_filter.mp hc).2 u
    have hidx_eq : idxFn (c, u) = multiCopyIdx I_n hU c u ⟨(g c).2 u, hlt⟩ :=
      Fin.ext (by rw [hidx_val (c, u) (Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩)]; rfl)
    have hclose := probeTree_true_implies_eval_close hαbar hB1 heps w0 mask hw_hid
      (L - 1) hL1 (targetTree u) (multiCopyIdx I_n hU c u ⟨(g c).2 u, hlt⟩) V hprobe x hx
    rw [← hidx_eq] at hclose; rw [← mul_sub, abs_mul, abs_div, abs_of_pos hS_rpos]
    exact (mul_le_mul (div_le_div_of_nonneg_right (hW_max u) hS_rpos.le) hclose (abs_nonneg _)
      (div_nonneg ((abs_nonneg _).trans (hW_max u)) hS_rpos.le)).trans_eq (by ring)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦ huterm u).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))

end RandomInitHelpers

/-! ### Main Theorems (`le16` and `le2`) -/

section MainApproxLemmas

private lemma rpow_inv_le_of_pow_le {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hxz : x ^ z ≤ y) :
    x ≤ y ^ (1 / z) := by
  calc x = (x ^ z) ^ (1 / z) := by rw [← Real.rpow_mul hx]; simp [hz.ne']
    _ ≤ y ^ (1 / z) := Real.rpow_le_rpow (Real.rpow_nonneg hx z) hxz (by positivity)

private lemma le16_width_packing_bound {d dStar L r D M_w P T_copy I_n N_n r_n n : ℕ}
    {p c4 : ℝ} (hL : 1 ≤ L) (hc4 : 0 < c4) (hn1 : (1 : ℝ) ≤ (n : ℝ))
    (hrn_pos : (0 : ℝ) < (r_n : ℝ)) (hδM_pos : 0 < (M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ)))
    (hT_le : (T_copy : ℝ) ≤
      (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) / (2 * p + (dStar : ℝ))))
    (hIn_le : (I_n : ℝ) ≤ 2 * ((r_n : ℝ) / (n : ℝ) ^ ((D + 1) * P + M_w)))
    (hNn_le : (N_n : ℝ) ≤ 2 * ((4 * c4 * Real.log (n : ℝ)) ^ P *
      (n : ℝ) ^ ((D + 1) * P) * (Real.log (n : ℝ)) ^ 2)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hn_N5 : 16 * 2 ^ d * (L : ℝ) * (r : ℝ) ^ (L + 1) * (4 * c4) ^ P *
        (((M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ))) / (2 * ((P + 2 : ℕ) : ℝ)))⁻¹ ^ (P + 2) ≤
      (n : ℝ) ^ (((M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ))) / 2)) :
    4 * r * (I_n * T_copy * N_n * (L * r ^ (L - 1))) ≤ r_n := by
  let δ_M := (M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ)); let θ := δ_M / (2 * ((P + 2 : ℕ) : ℝ))
  let C_u := 16 * 2 ^ d * (L : ℝ) * (r : ℝ) ^ (L + 1) * (4 * c4) ^ P
  let denW := (n : ℝ) ^ ((D + 1) * P + M_w); have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pow : (Real.log (n : ℝ)) ^ (P + 2) ≤ θ⁻¹ ^ (P + 2) * (n : ℝ) ^ (δ_M / 2) := by
    have h2 := pow_le_pow_left₀ hlog_pos.le
      (log_le_rpow_div (θ := θ) hn1 (by dsimp [θ]; positivity)) (P + 2)
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ θ) (P + 2), ← Real.rpow_mul hn_pos.le] at h2
    rwa [show θ * ((P + 2 : ℕ) : ℝ) = δ_M / 2 by dsimp [θ]; field_simp,
      div_eq_mul_inv, mul_comm, ← inv_pow] at h2
  have hrp : (n : ℝ) ^ (δ_M / 2) * (n : ℝ) ^ (-δ_M) = ((n : ℝ) ^ (δ_M / 2))⁻¹ := by
    rw [← Real.rpow_add hn_pos, show δ_M / 2 + -δ_M = -(δ_M / 2) by ring, Real.rpow_neg hn_pos.le]
  have hCu_nn : 0 ≤ C_u := by dsimp [C_u]; positivity
  have hlog_kill : C_u * (Real.log (n : ℝ)) ^ (P + 2) * (n : ℝ) ^ (-δ_M) ≤ 1 := calc
    C_u * (Real.log (n : ℝ)) ^ (P + 2) * (n : ℝ) ^ (-δ_M)
      ≤ (C_u * θ⁻¹ ^ (P + 2)) * ((n : ℝ) ^ (δ_M / 2) * (n : ℝ) ^ (-δ_M)) :=
        (by gcongr : _ ≤ C_u * (θ⁻¹ ^ (P + 2) * (n : ℝ) ^ (δ_M / 2)) * (n : ℝ) ^ (-δ_M)).trans_eq
          (by ring)
    _ ≤ (n : ℝ) ^ (δ_M / 2) * ((n : ℝ) ^ (δ_M / 2))⁻¹ := by rw [hrp]; gcongr
    _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne'
  have hden_cancel : ((n : ℝ) ^ ((D + 1) * P)) / denW = (n : ℝ) ^ (-(M_w : ℝ)) := by
    dsimp [denW]; rw [pow_add, ← Real.rpow_natCast (n : ℝ) ((D + 1) * P),
      ← Real.rpow_natCast (n : ℝ) M_w, Real.rpow_neg hn_pos.le]; field_simp
  have hr_pow : (r : ℝ) * (r : ℝ) * (r : ℝ) ^ (L - 1) = (r : ℝ) ^ (L + 1) := by
    rw [mul_assoc, ← pow_succ' (r : ℝ) (L - 1), Nat.sub_add_cancel hL, ← pow_succ']
  have hn_exp : (n : ℝ) ^ ((d : ℝ) / (2 * p + (dStar : ℝ))) * (n : ℝ) ^ (-(M_w : ℝ)) =
      (n : ℝ) ^ (-δ_M) := by rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ_M]; ring
  have hreal : ((4 * r * (I_n * T_copy * N_n * (L * r ^ (L - 1))) : ℕ) : ℝ) ≤ (r_n : ℝ) := calc
    ((4 * r * (I_n * T_copy * N_n * (L * r ^ (L - 1))) : ℕ) : ℝ)
      = 4 * (r : ℝ) * (I_n : ℝ) * (T_copy : ℝ) * (N_n : ℝ) * ((L : ℝ) * (r : ℝ) ^ (L - 1)) := by
        push_cast; ring
    _ ≤ 4 * (r : ℝ) * (2 * ((r_n : ℝ) / denW)) *
          ((r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) / (2 * p + (dStar : ℝ)))) *
          (2 * ((4 * c4 * Real.log (n : ℝ)) ^ P * (n : ℝ) ^ ((D + 1) * P) *
            (Real.log (n : ℝ)) ^ 2)) * ((L : ℝ) * (r : ℝ) ^ (L - 1)) := by gcongr
    _ = (r_n : ℝ) * (C_u * (Real.log (n : ℝ)) ^ (P + 2) * (n : ℝ) ^ (-δ_M)) := by
        dsimp [C_u]; rw [pow_add (Real.log (n : ℝ)) P 2, mul_pow (4 * c4) (Real.log (n : ℝ)) P,
          ← hn_exp, ← hden_cancel, ← hr_pow]; ring
    _ ≤ (r_n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog_kill hrn_pos.le
    _ = (r_n : ℝ) := mul_one _
  exact_mod_cast hreal

private lemma le16_single_tree_fail_exp_bound {D P N_n n : ℕ} {c4 A_n eps : ℝ}
    (hc4 : 0 < c4) (hA_pos : 0 < A_n) (hlog_pos : 0 < Real.log (n : ℝ)) (hn_pos : 0 < (n : ℝ))
    (heps_eq : eps = ((n : ℝ) ^ D)⁻¹) (hAn_le : A_n ≤ c4 * Real.log (n : ℝ) * (n : ℝ))
    (hNn_ge : (4 * c4 * Real.log (n : ℝ)) ^ P * (n : ℝ) ^ ((D + 1) * P) *
      (Real.log (n : ℝ)) ^ 2 ≤ (N_n : ℝ)) (hq_le1 : (eps / (4 * A_n)) ^ P ≤ 1) :
    (1 - (eps / (4 * A_n)) ^ P) ^ N_n ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
  let q_tree := (eps / (4 * A_n)) ^ P
  let denQ := (4 * c4 * Real.log (n : ℝ)) ^ P * (n : ℝ) ^ ((D + 1) * P)
  have hdiv : ((4 * c4 * Real.log (n : ℝ)) * (n : ℝ) ^ (D + 1))⁻¹ ≤ eps / (4 * A_n) := by
    rw [heps_eq, div_eq_mul_inv, ← mul_inv]; refine inv_anti₀ (by positivity) ?_
    calc (n : ℝ) ^ D * (4 * A_n)
        ≤ (n : ℝ) ^ D * (4 * (c4 * Real.log (n : ℝ) * (n : ℝ))) := by gcongr
      _ = (4 * c4 * Real.log (n : ℝ)) * (n : ℝ) ^ (D + 1) := by rw [pow_succ]; ring
  have hq_ge : denQ⁻¹ ≤ q_tree := by
    rw [show denQ⁻¹ = (((4 * c4 * Real.log (n : ℝ)) * (n : ℝ) ^ (D + 1))⁻¹) ^ P by
      dsimp [denQ]; rw [pow_mul, ← mul_pow, ← inv_pow]]
    exact pow_le_pow_left₀ (by positivity) hdiv P
  have hN_prod : (Real.log (n : ℝ)) ^ 2 ≤ (N_n : ℝ) * q_tree := by
    have hne : denQ ≠ 0 := by dsimp [denQ]; positivity
    rw [show (Real.log (n : ℝ)) ^ 2 = (denQ * (Real.log (n : ℝ)) ^ 2) * denQ⁻¹ by field_simp [hne]]
    exact mul_le_mul hNn_ge hq_ge (by positivity) (by positivity)
  calc (1 - q_tree) ^ N_n ≤ (Real.exp (-q_tree)) ^ N_n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hq_le1) (Real.one_sub_le_exp_neg q_tree) N_n
    _ = Real.exp (-((N_n : ℝ) * q_tree)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := Real.exp_le_exp.mpr (by linarith)

private lemma le16_goodEvent_compl_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d L r r_n T_copy I_n N_n n : ℕ} {A_n B eps : ℝ}
    (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n)
    (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n)
    (targetTree : Fin T_copy → TargetTree d r (L - 1))
    (hnull_init : μ.real {ω | ¬ IsInInitSupport A_n B (w0 ω)} = 0)
    (hm_nd : Measurable fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p)
    (hlaw_nd : μ.map (fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p) =
      Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A_n B)
    (hmarkov : (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A_n B).real
        {z | (I_n + 1) / 2 ≤ (Finset.univ.filter fun c : Fin I_n ↦
          ((runAllCopies I_n (multiCopyReader hL1 hU targetTree eps) ∅ z).2 c).1 = false).card} ≤
      2 * ((T_copy : ℝ) * Real.exp (-(Real.log (n : ℝ)) ^ 2)))
    (h2T_le_n : 2 * (T_copy : ℝ) ≤ (n : ℝ) ^ (d + 1 : ℕ)) :
    let out := fun ω ↦ (runAllCopies I_n (multiCopyReader hL1 hU targetTree eps) ∅
      (fun p ↦ nodeDataOf (w0 ω) (mask ω) p)).2
    let good := {ω | IsInInitSupport A_n B (w0 ω)} ∩
      {ω | I_n ≤ 2 * (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = true).card}
    μ.real goodᶜ ≤ (n : ℝ) ^ ((d : ℝ) + 1) * Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
  intro out good; let copyR := multiCopyReader hL1 hU targetTree eps
  let S_fail : Set ((p : Fin L × Fin r_n) → NodeData d r_n p.1.val) :=
    {z | (I_n + 1) / 2 ≤ (Finset.univ.filter fun c : Fin I_n ↦
      ((runAllCopies I_n copyR ∅ z).2 c).1 = false).card}
  have hm_Sfail : MeasurableSet S_fail :=
    ((measurable_of_countable_singleton fun g : Fin I_n → Bool × Finset (Fin L × Fin r_n) ↦
      (Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = false).card).comp
      (measurable_snd.comp (measurable_runAllCopies I_n copyR
        (measurable_multiCopyReader hL1 hU targetTree eps) ∅))) measurableSet_Ici
  have hcomp_sub : goodᶜ ⊆ {ω | ¬ IsInInitSupport A_n B (w0 ω)} ∪
      (fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p) ⁻¹' S_fail := fun ω hω ↦ by
    by_cases hinit : IsInInitSupport A_n B (w0 ω)
    · right
      have hnot : ¬ I_n ≤ 2 * (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = true).card :=
        fun h ↦ hω ⟨hinit, h⟩
      have hpart := Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ h1 h2 ↦ by
        simp [h1] at h2 : Disjoint (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = true)
          (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = false))
      rw [show (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = true) ∪
          (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = false) = Finset.univ by ext c; simp,
        Finset.card_univ, Fintype.card_fin] at hpart
      change (I_n + 1) / 2 ≤ (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = false).card; omega
    · exact Or.inl hinit
  have hmap : μ.real ((fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p) ⁻¹' S_fail) =
      (Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A_n B).real S_fail := by
    rw [← hlaw_nd, Measure.real_def, Measure.real_def, Measure.map_apply hm_nd hm_Sfail]
  have h1 := ((measureReal_mono (μ := μ) hcomp_sub).trans (measureReal_union_le _ _)).trans_eq
    (by rw [hnull_init, zero_add, hmap])
  refine (h1.trans hmarkov).trans ?_
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2T_le_n (Real.exp_pos _).le

private lemma le16_weight_sq_rpow_bound {d dStar r T_copy I_n N_n r_n n D P K_w M_w q : ℕ}
    {p c_out : ℝ} {K_tilde : ℕ}
    (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hn_pos : 0 < (n : ℝ)) (hrn_pos : 0 < (r_n : ℝ))
    (hIn_pos : 1 ≤ I_n) (hU : I_n * T_copy * N_n ≤ r_n) (hc_out : 0 < c_out)
    (hKtilde_pos : 0 < (K_tilde : ℝ))
    (hKtilde_le : (K_tilde : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
    (hTcopy_bd : (T_copy : ℝ) ≤
      (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * ((1 : ℝ) / (2 * p + (dStar : ℝ)))))
    (hIn_ge : (r_n : ℝ) / (n : ℝ) ^ ((D + 1) * P + M_w) ≤ (I_n : ℝ))
    (hKw_ge : (2 * (q : ℝ) + 3 * (d : ℝ)) * ((1 : ℝ) / (2 * p + (dStar : ℝ))) ≤ (K_w : ℝ))
    (outW : Fin T_copy → ℝ) (hW_max : ∀ u, |outW u| ≤ c_out * (K_tilde : ℝ) ^ (q + d))
    (g : Fin I_n → Bool × (Fin T_copy → ℕ))
    (hwit : ∀ c, (g c).1 = true → ∀ u : Fin T_copy, (g c).2 u < N_n)
    (hI_le : I_n ≤ 2 * (Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true).card) :
    ∑ k : Fin r_n, (wStarOfSurviving (N_n := N_n) outW g k) ^ 2 ≤
      (2 * (r : ℝ) * 2 ^ (2 * q + 3 * d) * c_out ^ 2) *
        (n : ℝ) ^ ((D + 1) * P + K_w + M_w) / (r_n : ℝ) := by
  let γ : ℝ := (1 : ℝ) / (2 * p + (dStar : ℝ)); let denWidth : ℝ := (n : ℝ) ^ ((D + 1) * P + M_w)
  have hdenW_pos : 0 < denWidth := pow_pos hn_pos _
  have hinv_In : 1 / (I_n : ℝ) ≤ denWidth / (r_n : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hIn_pos) hrn_pos, one_mul,
      ← div_mul_cancel₀ (r_n : ℝ) hdenW_pos.ne']
    nth_rw 2 [mul_comm]; exact mul_le_mul_of_nonneg_right hIn_ge hdenW_pos.le
  have hK_2qd : ((K_tilde : ℝ) ^ (q + d)) ^ 2 ≤
      2 ^ (2 * q + 2 * d) * (n : ℝ) ^ ((2 * (q : ℝ) + 2 * (d : ℝ)) * γ) := by
    rw [show (n : ℝ) ^ ((2 * (q : ℝ) + 2 * (d : ℝ)) * γ) = (((n : ℝ) ^ γ) ^ (q + d)) ^ 2 by
        rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ γ) ((q + d) * 2), ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; ring,
      show (2 : ℝ) ^ (2 * q + 2 * d) = ((2 : ℝ) ^ (q + d)) ^ 2 by rw [← pow_mul]; congr 1; omega,
      ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hKtilde_pos.le hKtilde_le (q + d)) 2
  have hpow_Kw : (n : ℝ) ^ ((2 * (q : ℝ) + 3 * (d : ℝ)) * γ) ≤ (n : ℝ) ^ K_w := by
    rw [← Real.rpow_natCast (n : ℝ) K_w]; exact Real.rpow_le_rpow_of_exponent_le hn1 hKw_ge
  have hsq_p : (c_out * (K_tilde : ℝ) ^ (q + d)) ^ 2 ≤
      c_out ^ 2 * (2 ^ (2 * q + 2 * d) * (n : ℝ) ^ ((2 * (q : ℝ) + 2 * (d : ℝ)) * γ)) := by
    rw [mul_pow]; gcongr
  have hrp_prod : (n : ℝ) ^ ((d : ℝ) * γ) * (n : ℝ) ^ ((2 * (q : ℝ) + 2 * (d : ℝ)) * γ) =
      (n : ℝ) ^ ((2 * (q : ℝ) + 3 * (d : ℝ)) * γ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc ∑ k : Fin r_n, (wStarOfSurviving (N_n := N_n) outW g k) ^ 2
      ≤ 2 * (T_copy : ℝ) * (c_out * (K_tilde : ℝ) ^ (q + d)) ^ 2 * (1 / (I_n : ℝ)) := by
        simpa [div_eq_mul_inv] using sum_sq_wStarOfSurviving_le hU hIn_pos outW hW_max g hwit hI_le
    _ ≤ 2 * ((r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * γ)) *
          (c_out ^ 2 * (2 ^ (2 * q + 2 * d) * (n : ℝ) ^ ((2 * (q : ℝ) + 2 * (d : ℝ)) * γ))) *
          (denWidth / (r_n : ℝ)) := by gcongr
    _ = (2 * (r : ℝ) * 2 ^ (2 * q + 3 * d) * c_out ^ 2) *
          ((n : ℝ) ^ ((d : ℝ) * γ) * (n : ℝ) ^ ((2 * (q : ℝ) + 2 * (d : ℝ)) * γ)) *
          (denWidth / (r_n : ℝ)) := by
        rw [show 2 * q + 3 * d = d + (2 * q + 2 * d) by omega, pow_add]; ring
    _ ≤ (2 * (r : ℝ) * 2 ^ (2 * q + 3 * d) * c_out ^ 2) *
          (n : ℝ) ^ K_w * (denWidth / (r_n : ℝ)) := by rw [hrp_prod]; gcongr
    _ = (2 * (r : ℝ) * 2 ^ (2 * q + 3 * d) * c_out ^ 2) *
          (n : ℝ) ^ ((D + 1) * P + K_w + M_w) / (r_n : ℝ) := by
        dsimp [denWidth]; rw [show (D + 1) * P + K_w + M_w = K_w + ((D + 1) * P + M_w) by omega,
          pow_add]; ring

private lemma le16_approx_rpow_bound {d dStar L r r_n T_copy I_n N_n M_sub n D : ℕ}
    {p αbar B c_out c_err₁ : ℝ} {K_tilde : ℕ}
    (hp : 0 < p) (hL1 : L - 1 < L) (hU : I_n * T_copy * N_n ≤ r_n) (hrn_pos : 0 < r_n)
    (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hn_pos : 0 < (n : ℝ)) (hαbar : 1 ≤ αbar) (hB1 : 1 ≤ B)
    (hc_out : 0 < c_out) (hc_err1 : 0 < c_err₁) (hKtilde_pos : 0 < (K_tilde : ℝ))
    (hKtilde_ge : (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))) ≤ (K_tilde : ℝ))
    (hKtilde_le : (K_tilde : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
    (hTcopy_bd : (T_copy : ℝ) ≤
      (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * ((1 : ℝ) / (2 * p + (dStar : ℝ)))))
    (hD_ge : (p + (smoothOrder p : ℝ) + 2 * (d : ℝ)) / (2 * p + (dStar : ℝ)) ≤ (D : ℝ))
    (w0 : WeightVec d L r_n) (mask : PruneMask L r_n)
    (hw_hid : ∀ (l' : Fin (L - 1)) (a k : Fin r_n), |w0 (.hiddenW l' a k)| ≤ B)
    (targetTree : Fin T_copy → TargetTree d r (L - 1)) (outW : Fin T_copy → ℝ)
    (hW_max : ∀ u, |outW u| ≤ c_out * (K_tilde : ℝ) ^ (smoothOrder p + d))
    (g : Fin I_n → Bool × (Fin T_copy → ℕ))
    (hwit : ∀ c : Fin I_n, (g c).1 = true → ∀ u : Fin T_copy,
      ∃ (hlt : (g c).2 u < N_n) (V : Finset (Fin L × Fin r_n)),
        (probeTree (L - 1) hL1 (targetTree u) (multiCopyIdx I_n hU c u ⟨(g c).2 u, hlt⟩)
          ((n : ℝ) ^ D)⁻¹ V (fun p ↦ nodeDataOf w0 mask p)).1 = true)
    (hS_pos : 1 ≤ (Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true).card)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (wSub : Fin M_sub → WeightVec d L r)
    {x : EuclideanSpace ℝ (Fin d)} (hx_c : x ∈ closedCube d αbar)
    (hsum_sub : ∑ u : Fin T_copy, outW u * (targetTree u).eval x =
      ∑ s : Fin M_sub, evalNet (wSub s) x)
    (hm_approx : |m x - ∑ s : Fin M_sub, evalNet (wSub s) x| ≤ c_err₁ / (K_tilde : ℝ) ^ p) :
    let C_tree : ℝ := (d + 1 : ℝ) * αbar * (2 * (r : ℝ) + 1) ^ (L - 1) * B ^ (L - 1)
    |∑ idx : Fin r_n, wStarOfSurviving (N_n := N_n) outW g idx *
          evalLayerNet (pruneProj mask w0) (L - 1) idx x - m x| ≤
      (c_err₁ + (r : ℝ) * 2 ^ (smoothOrder p + 2 * d) * c_out * C_tree) *
        (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ))) := by
  intro C_tree; let q := smoothOrder p; let γ : ℝ := (1 : ℝ) / (2 * p + (dStar : ℝ))
  let eps : ℝ := ((n : ℝ) ^ D)⁻¹
  have htree_err := sum_wStarOfSurviving_mul_eval_sub_le hL1 hU hrn_pos hαbar hB1 (by positivity)
    w0 mask hw_hid targetTree outW hW_max g hwit hS_pos hx_c hsum_sub
  have hK_qd : (K_tilde : ℝ) ^ (q + d) ≤ 2 ^ (q + d) * (n : ℝ) ^ (((q : ℝ) + (d : ℝ)) * γ) := by
    rw [show (n : ℝ) ^ (((q : ℝ) + (d : ℝ)) * γ) = ((n : ℝ) ^ γ) ^ (q + d) by
      rw [← Real.rpow_natCast ((n : ℝ) ^ γ) (q + d), ← Real.rpow_mul hn_pos.le]
      congr 1; push_cast; ring, ← mul_pow]
    exact pow_le_pow_left₀ hKtilde_pos.le hKtilde_le (q + d)
  have heps_rpow : eps = (n : ℝ) ^ (-(D : ℝ)) := by simp [eps, Real.rpow_neg hn_pos.le]
  have hpow_le : (n : ℝ) ^ (((q : ℝ) + 2 * (d : ℝ)) * γ - (D : ℝ)) ≤
      (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ))) := Real.rpow_le_rpow_of_exponent_le hn1 (by
    have hdiv : ((q : ℝ) + 2 * (d : ℝ)) * γ =
        ((smoothOrder p : ℝ) + 2 * (d : ℝ)) / (2 * p + (dStar : ℝ)) := by dsimp [γ, q]; ring
    linarith [show (p + (smoothOrder p : ℝ) + 2 * (d : ℝ)) / (2 * p + (dStar : ℝ)) =
      p / (2 * p + (dStar : ℝ)) + ((smoothOrder p : ℝ) + 2 * (d : ℝ)) / (2 * p + (dStar : ℝ))
      by ring, show -p / (2 * p + (dStar : ℝ)) = -(p / (2 * p + (dStar : ℝ))) by ring])
  have hrp_prod : (n : ℝ) ^ ((d : ℝ) * γ) * (n : ℝ) ^ (((q : ℝ) + (d : ℝ)) * γ) *
      (n : ℝ) ^ (-(D : ℝ)) = (n : ℝ) ^ (((q : ℝ) + 2 * (d : ℝ)) * γ - (D : ℝ)) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
  have htree_rate : (T_copy : ℝ) * (c_out * (K_tilde : ℝ) ^ (q + d)) * (C_tree * eps) ≤
      ((r : ℝ) * 2 ^ (q + 2 * d) * c_out * C_tree) *
        (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ))) :=
    calc (T_copy : ℝ) * (c_out * (K_tilde : ℝ) ^ (q + d)) * (C_tree * eps)
        ≤ ((r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * γ)) *
            (c_out * (2 ^ (q + d) * (n : ℝ) ^ (((q : ℝ) + (d : ℝ)) * γ))) *
            (C_tree * (n : ℝ) ^ (-(D : ℝ))) := by rw [← heps_rpow]; gcongr
      _ = ((r : ℝ) * 2 ^ (q + 2 * d) * c_out * C_tree) *
            ((n : ℝ) ^ ((d : ℝ) * γ) * (n : ℝ) ^ (((q : ℝ) + (d : ℝ)) * γ) *
              (n : ℝ) ^ (-(D : ℝ))) := by
          rw [show q + 2 * d = d + (q + d) by omega, pow_add]; ring
      _ ≤ _ := by rw [hrp_prod]; gcongr
  have hKp : ((K_tilde : ℝ) ^ p)⁻¹ ≤ (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ))) :=
    (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p)
      (Real.rpow_le_rpow (by positivity) hKtilde_ge hp.le)).trans_eq (by
        rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]; congr 1; ring)
  have hsub_rate : |∑ s : Fin M_sub, evalNet (wSub s) x - m x| ≤
      c_err₁ * (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ))) := by
    rw [abs_sub_comm]; exact (hm_approx.trans_eq (div_eq_mul_inv _ _)).trans (by gcongr)
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (htree_err.trans htree_rate) hsub_rate).trans_eq (by ring))

private theorem le16_construct_from_data {d dStar L r r_n D K_w M_w P n I_n N_n K_tilde M_sub : ℕ}
    {p α αbar B c_out c_err₁ A_n : ℝ} (hp : 0 < p) (hL : 1 ≤ L)
    (hL1 : L - 1 < L) (hr1 : 1 ≤ r) (hr_le_rn : r ≤ r_n) (hαbar1 : 1 ≤ αbar)
    (hcube_sub : closedCube d α ⊆ halfOpenCube d αbar) (hB1 : 1 ≤ B) (hBA : B ≤ A_n)
    (hA_pos : 0 < A_n) (hc_out_pos : 0 < c_out) (hc_err1_pos : 0 < c_err₁)
    (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hn_pos : 0 < (n : ℝ)) (hrn_pos : (0 : ℝ) < (r_n : ℝ))
    (hrn_nat_pos : 0 < r_n)
    (hD_ge : (p + (smoothOrder p : ℝ) + 2 * (d : ℝ)) / (2 * p + (dStar : ℝ)) ≤ (D : ℝ))
    (hKw_ge : (2 * (smoothOrder p : ℝ) + 3 * (d : ℝ)) / (2 * p + (dStar : ℝ)) ≤ (K_w : ℝ))
    (hKtilde_pos : 0 < (K_tilde : ℝ))
    (hKtilde_ge : (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))) ≤ (K_tilde : ℝ))
    (hKtilde_le : (K_tilde : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
    (hTcopy_bd : ((M_sub * r : ℕ) : ℝ) ≤
      (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * ((1 : ℝ) / (2 * p + (dStar : ℝ)))))
    (h2T_le_n : 2 * ((M_sub * r : ℕ) : ℝ) ≤ (n : ℝ) ^ (d + 1 : ℕ)) (hIn_pos : 1 ≤ I_n)
    (hIn_ge : (r_n : ℝ) / (n : ℝ) ^ ((D + 1) * P + M_w) ≤ (I_n : ℝ))
    (hU_rn : I_n * (M_sub * r) * N_n ≤ r_n)
    (hUmax_bd : 4 * r * (I_n * (M_sub * r) * N_n * (L * r ^ (L - 1))) ≤ r_n)
    (heps_le_B : ((n : ℝ) ^ D)⁻¹ ≤ B)
    (hqpow_le_exp : (1 - (((n : ℝ) ^ D)⁻¹ / (4 * A_n)) ^ P) ^ N_n ≤
      Real.exp (-(Real.log (n : ℝ)) ^ 2))
    (hIn_bound : αbar * (K_tilde : ℝ) * Real.log (K_tilde : ℝ) ≤ A_n)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (wSub : Fin M_sub → WeightVec d L r)
    (hw_inW : ∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K_tilde : ℝ) * Real.log (K_tilde : ℝ))
    (hw_inB : ∀ s i, |wSub s (.inputB i)| ≤ αbar * (K_tilde : ℝ) * Real.log (K_tilde : ℝ))
    (hw_hidW : ∀ s l i k, |wSub s (.hiddenW l i k)| ≤ B)
    (hw_hidB : ∀ s l i, |wSub s (.hiddenB l i)| ≤ B)
    (hw_out : ∀ s k, |wSub s (.outputW k)| ≤ c_out * (K_tilde : ℝ) ^ (smoothOrder p + d))
    (hP : ∀ s k, activeParamCost (unrollWeightVec (wSub s) (L - 1) hL1 k) ≤ P)
    (hm_approx : ∀ x ∈ halfOpenCube d αbar,
      |m x - ∑ s : Fin M_sub, evalNet (wSub s) x| ≤ c_err₁ / (K_tilde : ℝ) ^ p)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w0 : Ω → WeightVec d L r_n)
    (mask : Ω → PruneMask L r_n) (hw0 : IsUniformWeightInit μ A_n B w0)
    (hmask : IsUniformPruneLaw μ r mask) (hind : IndepFun w0 mask μ) :
    let C_tree : ℝ := (d + 1 : ℝ) * αbar * (2 * (r : ℝ) + 1) ^ (L - 1) * B ^ (L - 1)
    let c_err : ℝ := c_err₁ + (r : ℝ) * 2 ^ (smoothOrder p + 2 * d) * c_out * C_tree
    let c_w : ℝ := 2 * (r : ℝ) * 2 ^ (2 * smoothOrder p + 3 * d) * c_out ^ 2
    ∃ (goodEvent : Set Ω) (wStar : Ω → Fin r_n → ℝ), MeasurableSet goodEvent ∧
      μ.real goodEventᶜ ≤ (n : ℝ) ^ ((d : ℝ) + 1) * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
      Measurable wStar ∧ (∀ ω, ∑ k : Fin r_n, (wStar ω k) ^ 2 ≤
        c_w * (n : ℝ) ^ ((D + 1) * P + K_w + M_w) / (r_n : ℝ)) ∧
      (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d α, |∑ k : Fin r_n,
        wStar ω k * evalLayerNet (pruneProj (mask ω) (w0 ω)) (L - 1) k x - m x| ≤
          c_err * (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ)))) := by
  have := hw0.2.2.1.isProbabilityMeasure; let T_copy := M_sub * r; let eps : ℝ := ((n : ℝ) ^ D)⁻¹
  let targetTree : Fin T_copy → TargetTree d r (L - 1) := fun u ↦
    unrollWeightVec (wSub (finProdFinEquiv.symm u).1) (L - 1) hL1 (finProdFinEquiv.symm u).2
  let outW : Fin T_copy → ℝ := fun u ↦
    wSub (finProdFinEquiv.symm u).1 (.outputW (finProdFinEquiv.symm u).2)
  have htree_range : ∀ u : Fin T_copy, (targetTree u).InRange A_n B := fun u ↦
    TargetTree.inRange_unrollWeightVec _ (fun i j ↦ (hw_inW _ i j).trans hIn_bound)
      (fun i ↦ (hw_inB _ i).trans hIn_bound) (hw_hidW _) (hw_hidB _) (L - 1) hL1 _
  have hmarkov := le16_multiCopy_markov_bound hL hL1 hr1 hr_le_rn hA_pos hB1 hBA (by positivity)
    heps_le_B hIn_pos hU_rn hUmax_bd hqpow_le_exp targetTree htree_range (fun u ↦ hP _ _)
  let nd ω p := nodeDataOf (w0 ω) (mask ω) p
  have hm_nd : Measurable nd :=
    measurable_pi_iff.mpr fun p ↦ (measurable_nodeDataOf p).comp (hw0.1.prodMk hmask.1)
  have hlaw_nd := nodeDataOf_law hL hr_le_rn hA_pos (by linarith) hw0 hmask hind
  let copyR := multiCopyReader hL1 hU_rn targetTree eps
  let ext := multiCopyExtract hL1 hU_rn targetTree eps
  let outRaw ω := (runAllCopies I_n copyR ∅ (nd ω)).2
  have hm_outRaw : Measurable outRaw := (measurable_snd.comp
    (measurable_runAllCopies I_n copyR
      (measurable_multiCopyReader hL1 hU_rn targetTree eps) ∅)).comp hm_nd
  let out ω c := ((outRaw ω c).1, ext c (outRaw ω c).2 (nd ω))
  have hm_out : Measurable out := measurable_pi_iff.mpr fun c ↦
    (measurable_fst.comp ((measurable_pi_apply c).comp hm_outRaw)).prodMk
      (measurable_compose_finset_gen (fun ω ↦ outRaw ω c) (fun U ω ↦ ext c U (nd ω))
        ((measurable_pi_apply c).comp hm_outRaw)
        (fun U ↦ (measurable_multiCopyExtract hL1 hU_rn targetTree eps c U).comp hm_nd))
  let surviving (g : Fin I_n → Bool × Finset (Fin L × Fin r_n)) :=
    Finset.univ.filter fun c : Fin I_n ↦ (g c).1 = true
  let goodEvent : Set Ω :=
    {ω | IsInInitSupport A_n B (w0 ω)} ∩ {ω | I_n ≤ 2 * (surviving (outRaw ω)).card}
  have hm_good : MeasurableSet goodEvent := (measurableSet_isInInitSupport A_n B hw0.1).inter
    (((measurable_of_countable_singleton fun g ↦ (surviving g).card).comp hm_outRaw)
      (measurableSet_Ici.preimage (measurable_const_mul 2)))
  classical
  let wStar : Ω → Fin r_n → ℝ := fun ω ↦
    if ω ∈ goodEvent then wStarOfSurviving (N_n := N_n) outW (out ω) else 0
  have hm_wStar : Measurable wStar := Measurable.ite hm_good
    ((measurable_of_countable_singleton (wStarOfSurviving (N_n := N_n) outW)).comp hm_out)
    measurable_const
  refine ⟨goodEvent, wStar, hm_good, le16_goodEvent_compl_bound hL1 hU_rn w0 mask targetTree
    (by rw [Measure.real_def, ae_iff.mp hw0.2.1, ENNReal.toReal_zero])
    hm_nd hlaw_nd hmarkov h2T_le_n, hm_wStar, fun ω ↦ ?_, fun ω hω x hx ↦ ?_⟩
  · dsimp [wStar]; split_ifs with hω
    · exact le16_weight_sq_rpow_bound hn1 hn_pos hrn_pos hIn_pos hU_rn hc_out_pos hKtilde_pos
        hKtilde_le hTcopy_bd hIn_ge (by rwa [mul_one_div]) outW (fun u ↦ hw_out _ _) (out ω)
        (fun c hc u ↦ (multiCopy_witness hL1 hU_rn targetTree eps (nd ω) c hc u).choose)
        (by convert hω.2 using 2)
    · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg hn_pos.le _)) hrn_pos.le
  · dsimp [wStar]; split_ifs
    have hS_pos : 1 ≤ (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = true).card := by
      have hI_le : I_n ≤ 2 * (surviving (outRaw ω)).card := hω.2
      rw [show (Finset.univ.filter fun c : Fin I_n ↦ (out ω c).1 = true) =
        surviving (outRaw ω) by congr 1]
      by_contra h0; simp only [Nat.not_le, Nat.lt_one_iff] at h0
      rw [h0, mul_zero] at hI_le; omega
    have hsum_sub : ∑ u : Fin T_copy, outW u * (targetTree u).eval x =
        ∑ s : Fin M_sub, evalNet (wSub s) x :=
      (Fintype.sum_equiv finProdFinEquiv.symm _ (fun sk : Fin M_sub × Fin r ↦
        wSub sk.1 (.outputW sk.2) * (unrollWeightVec (wSub sk.1) (L - 1) hL1 sk.2).eval x)
        fun _ ↦ rfl).trans (by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun s _ ↦ ((evalNet_eq_sum hL (wSub s) x).trans
            (Finset.sum_congr rfl fun k _ ↦ by rw [TargetTree.eval_unrollWeightVec])).symm)
    exact le16_approx_rpow_bound hp hL1 hU_rn hrn_nat_pos hn1 hn_pos hαbar1 hB1 hc_out_pos
      hc_err1_pos hKtilde_pos hKtilde_ge hKtilde_le hTcopy_bd hD_ge (w0 ω) (mask ω)
      (fun l' a k ↦ abs_le.mpr (hω.1.2.2.2.1 l' a k)) targetTree outW (fun u ↦ hw_out _ _)
      (out ω) (fun c hc u ↦ multiCopy_witness hL1 hU_rn targetTree eps (nd ω) c hc u)
      hS_pos wSub (halfOpenCube_subset_closedCube d αbar (hcube_sub hx)) hsum_sub
      (hm_approx x (hcube_sub hx))

private lemma le16_k_setup {dStar K₀ n : ℕ} {p αbar B c4 : ℝ}
    (hdStar : 1 ≤ dStar) (hp : 0 < p) (hαbar : 1 ≤ αbar) (hB1 : 1 ≤ B) (hc4_ge : 4 * αbar ≤ c4)
    (hK02 : 2 ≤ K₀) (hn3 : 3 ≤ n) (hN1 : (K₀ : ℝ) ^ (2 * p + (dStar : ℝ)) ≤ (n : ℝ))
    (hN2 : B ^ (2 * p + (dStar : ℝ)) ≤ (n : ℝ)) :
    let γ : ℝ := (1 : ℝ) / (2 * p + (dStar : ℝ))
    let A_n : ℝ := c4 * Real.log (n : ℝ) * (n : ℝ) ^ γ
    ∃ K_tilde : ℕ, K₀ ≤ K_tilde ∧ (0 : ℝ) < (K_tilde : ℝ) ∧
      (n : ℝ) ^ γ ≤ (K_tilde : ℝ) ∧ (K_tilde : ℝ) ≤ 2 * (n : ℝ) ^ γ ∧
      αbar * (K_tilde : ℝ) * Real.log (K_tilde : ℝ) ≤ A_n ∧ B ≤ A_n ∧ 0 < A_n ∧
      1 ≤ Real.log (n : ℝ) ∧ γ ≤ 1 := by
  intro γ A_n; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hden1 : 1 < 2 * p + (dStar : ℝ) := by linarith [(by exact_mod_cast hdStar : (1 : ℝ) ≤ dStar)]
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by linarith)]; linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]))
  have hc4_1 : 1 ≤ c4 := (by linarith : (1 : ℝ) ≤ 4 * αbar).trans hc4_ge
  have hBA : B ≤ A_n := by
    have hB_le := rpow_inv_le_of_pow_le (by linarith) (z := 2 * p + (dStar : ℝ)) (by linarith) hN2
    calc B ≤ 1 * (n : ℝ) ^ γ := by linarith [Real.rpow_nonneg hn_pos.le γ]
      _ ≤ (c4 * Real.log (n : ℝ)) * (n : ℝ) ^ γ := mul_le_mul_of_nonneg_right
          (one_le_mul_of_one_le_of_one_le hc4_1 hlog_ge1) (Real.rpow_nonneg hn_pos.le γ)
      _ = A_n := by ring
  let K_tilde := Nat.ceil ((n : ℝ) ^ γ)
  have hK0_le : K₀ ≤ K_tilde := (Nat.cast_le (α := ℝ)).mp
    ((rpow_inv_le_of_pow_le (Nat.cast_nonneg K₀) (z := 2 * p + (dStar : ℝ)) (by linarith) hN1).trans
      (Nat.le_ceil _))
  have hKpos : (0 : ℝ) < (K_tilde : ℝ) := by have : 2 ≤ K_tilde := hK02.trans hK0_le; positivity
  have hKle : (K_tilde : ℝ) ≤ 2 * (n : ℝ) ^ γ :=
    nat_ceil_le_two_mul (Real.one_le_rpow hn1 (by dsimp [γ]; positivity))
  have hIn_bd : αbar * (K_tilde : ℝ) * Real.log (K_tilde : ℝ) ≤ A_n := by
    have hrp : (n : ℝ) ^ γ ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hγ_le1).trans_eq (Real.rpow_one _)
    have hK_nsq : (K_tilde : ℝ) ≤ (n : ℝ) ^ 2 := hKle.trans ((by linarith :
      2 * (n : ℝ) ^ γ ≤ 2 * (n : ℝ)).trans ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : 2 ≤ n)) hn_pos.le).trans_eq (sq _).symm))
    have hlogK_le : Real.log (K_tilde : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log hKpos hK_nsq; rwa [Real.log_pow, Nat.cast_ofNat] at h1
    calc αbar * (K_tilde : ℝ) * Real.log (K_tilde : ℝ)
        ≤ αbar * (2 * (n : ℝ) ^ γ) * (2 * Real.log (n : ℝ)) := mul_le_mul
          (mul_le_mul_of_nonneg_left hKle (by positivity)) hlogK_le
          (Real.log_nonneg (by exact_mod_cast Nat.le_trans (by decide) (hK02.trans hK0_le)))
          (by positivity)
      _ = (4 * αbar) * Real.log (n : ℝ) * (n : ℝ) ^ γ := by ring
      _ ≤ c4 * Real.log (n : ℝ) * (n : ℝ) ^ γ := by gcongr
  exact ⟨K_tilde, hK0_le, hKpos, Nat.le_ceil _, hKle, hIn_bd, hBA,
    lt_of_lt_of_le (by linarith) hBA, hlog_ge1, hγ_le1⟩

private lemma le16_in_setup {d dStar L r D M_w P n r_n K_tilde : ℕ} {p B c4 : ℝ}
    (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hMw1 : 1 ≤ M_w)
    (hδM_pos : 0 < (M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ))) (hB1 : 1 ≤ B) (hc4_1 : 1 ≤ c4)
    (hn3 : 3 ≤ n) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hγ_le1 : (1 : ℝ) / (2 * p + (dStar : ℝ)) ≤ 1)
    (hBA : B ≤ c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
    (hA_pos : 0 < c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
    (hKtilde_pos : 0 < (K_tilde : ℝ))
    (hKtilde_le : (K_tilde : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
    (hN3 : 2 * (r : ℝ) * 2 ^ d ≤ (n : ℝ)) (hN4 : r ≤ n)
    (hN5 : (16 * 2 ^ d * (L : ℝ) * (r : ℝ) ^ (L + 1) * (4 * c4) ^ P *
        (((M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ))) /
          (2 * ((P + 2 : ℕ) : ℝ)))⁻¹ ^ (P + 2)) ^
        (2 / ((M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ)))) ≤ (n : ℝ))
    (hr_n : (n : ℝ) ^ ((D + 1) * P + M_w) ≤ (r_n : ℝ)) :
    let γ : ℝ := (1 : ℝ) / (2 * p + (dStar : ℝ))
    let A_n : ℝ := c4 * Real.log (n : ℝ) * (n : ℝ) ^ γ
    ∃ I_n N_n : ℕ, 0 < (r_n : ℝ) ∧ 0 < r_n ∧ r ≤ r_n ∧
      ((K_tilde ^ d * r : ℕ) : ℝ) ≤ (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * γ) ∧
      2 * ((K_tilde ^ d * r : ℕ) : ℝ) ≤ (n : ℝ) ^ (d + 1 : ℕ) ∧
      1 ≤ I_n ∧ (r_n : ℝ) / (n : ℝ) ^ ((D + 1) * P + M_w) ≤ (I_n : ℝ) ∧
      I_n * (K_tilde ^ d * r) * N_n ≤ r_n ∧
      4 * r * (I_n * (K_tilde ^ d * r) * N_n * (L * r ^ (L - 1))) ≤ r_n ∧
      ((n : ℝ) ^ D)⁻¹ ≤ B ∧
      (1 - (((n : ℝ) ^ D)⁻¹ / (4 * A_n)) ^ P) ^ N_n ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
  intro γ A_n; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hTcopy_bd : ((K_tilde ^ d * r : ℕ) : ℝ) ≤ (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * γ) := by
    have hrp_d : ((n : ℝ) ^ γ) ^ d = (n : ℝ) ^ ((d : ℝ) * γ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ γ) d, ← Real.rpow_mul hn_pos.le, mul_comm]
    calc ((K_tilde ^ d * r : ℕ) : ℝ) = (K_tilde : ℝ) ^ d * (r : ℝ) := by push_cast; ring
      _ ≤ (2 * (n : ℝ) ^ γ) ^ d * (r : ℝ) := by gcongr
      _ = (r : ℝ) * 2 ^ d * (n : ℝ) ^ ((d : ℝ) * γ) := by rw [mul_pow, hrp_d]; ring
  have h2T_le_n : 2 * ((K_tilde ^ d * r : ℕ) : ℝ) ≤ (n : ℝ) ^ (d + 1 : ℕ) := by
    have hdγ_le : (n : ℝ) ^ ((d : ℝ) * γ) ≤ (n : ℝ) ^ (d : ℕ) := by
      rw [← Real.rpow_natCast (n : ℝ) d]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (mul_le_of_le_one_right (Nat.cast_nonneg d) hγ_le1)
    calc 2 * ((K_tilde ^ d * r : ℕ) : ℝ)
        ≤ (2 * (r : ℝ) * 2 ^ d) * (n : ℝ) ^ ((d : ℝ) * γ) :=
          (mul_le_mul_of_nonneg_left hTcopy_bd two_pos.le).trans_eq (by ring)
      _ ≤ (n : ℝ) * (n : ℝ) ^ (d : ℕ) :=
          mul_le_mul hN3 hdγ_le (Real.rpow_nonneg hn_pos.le _) hn_pos.le
      _ = (n : ℝ) ^ (d + 1 : ℕ) := by rw [pow_succ']
  let denWidth : ℝ := (n : ℝ) ^ ((D + 1) * P + M_w)
  have hdenW_pos : 0 < denWidth := pow_pos hn_pos _
  have hrn_pos : (0 : ℝ) < (r_n : ℝ) := lt_of_lt_of_le hdenW_pos hr_n
  have hn_le_den : (n : ℝ) ≤ denWidth := by
    simpa [pow_one] using pow_le_pow_right₀ hn1 (Nat.le_trans hMw1 (Nat.le_add_left _ _))
  have hr_le_rn : r ≤ r_n :=
    Nat.cast_le (α := ℝ).mp ((Nat.cast_le.mpr hN4).trans (hn_le_den.trans hr_n))
  let I_n := Nat.ceil ((r_n : ℝ) / denWidth)
  let N_raw : ℝ := (4 * c4 * Real.log (n : ℝ)) ^ P * (n : ℝ) ^ ((D + 1) * P) *
    (Real.log (n : ℝ)) ^ 2
  have hNraw_ge1 : 1 ≤ N_raw := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hlog_ge1)) (one_le_pow₀ hn1))
    (one_le_pow₀ hlog_ge1)
  let N_n := Nat.ceil N_raw; let δ_M := (M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ))
  let θ := δ_M / (2 * ((P + 2 : ℕ) : ℝ))
  let C_u := 16 * 2 ^ d * (L : ℝ) * (r : ℝ) ^ (L + 1) * (4 * c4) ^ P
  have hn_N5 : C_u * θ⁻¹ ^ (P + 2) ≤ (n : ℝ) ^ (δ_M / 2) := by
    have hpos : 0 ≤ C_u * θ⁻¹ ^ (P + 2) := by dsimp [C_u, θ]; positivity
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hN5 (by positivity))
    rw [← Real.rpow_mul hpos, div_mul_div_comm, mul_comm 2 δ_M,
      div_self (mul_ne_zero hδM_pos.ne' two_ne_zero), Real.rpow_one]
  have hUmax_bd : 4 * r * (I_n * (K_tilde ^ d * r) * N_n * (L * r ^ (L - 1))) ≤ r_n :=
    le16_width_packing_bound hL (by positivity) hn1 hrn_pos hδM_pos
      (hTcopy_bd.trans_eq (by dsimp [γ]; rw [mul_one_div]))
      (nat_ceil_le_two_mul ((one_le_div hdenW_pos).mpr hr_n)) (nat_ceil_le_two_mul hNraw_ge1)
      (by linarith) hn_N5
  have heps_le_B : ((n : ℝ) ^ D)⁻¹ ≤ B := (inv_le_one_of_one_le₀ (one_le_pow₀ hn1)).trans hB1
  exact ⟨I_n, N_n, hrn_pos, by exact_mod_cast hrn_pos, hr_le_rn, hTcopy_bd, h2T_le_n,
    Nat.one_le_ceil_iff.mpr (by linarith [(one_le_div hdenW_pos).mpr hr_n]), Nat.le_ceil _,
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hL (Nat.one_le_pow _ _ hr1)))
      ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hr1)).trans hUmax_bd),
    hUmax_bd, heps_le_B, le16_single_tree_fail_exp_bound (by positivity) hA_pos (by linarith) hn_pos
      rfl (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hn1
        hγ_le1).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.le_ceil _)
      (pow_le_one₀ (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith [heps_le_B.trans hBA])))⟩

private theorem le16_core {d : ℕ} {p α : ℝ} (hd : 1 ≤ d) (hp : 0 < p) (hα : 0 < α) :
    ∃ (B₀ c4₀ c_fail : ℝ), 1 ≤ B₀ ∧ 0 < c4₀ ∧ 0 < c_fail ∧
      ∀ B c4 : ℝ, B₀ ≤ B → c4₀ ≤ c4 →
        ∀ {dStar L r D K_w M_w P : ℕ} {C : ℝ}, 1 ≤ dStar → 0 < C → (hL : 1 ≤ L) →
          Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L → 4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ) →
          (p + (smoothOrder p : ℝ) + 2 * (d : ℝ)) / (2 * p + (dStar : ℝ)) ≤ (D : ℝ) →
          (2 * (smoothOrder p : ℝ) + 3 * (d : ℝ)) / (2 * p + (dStar : ℝ)) ≤ (K_w : ℝ) →
          1 ≤ M_w → (d : ℝ) / (2 * p + (dStar : ℝ)) < (M_w : ℝ) →
          (∀ (w : WeightVec d L r),
            (∀ (l : Fin (L - 1)) (i : Fin r), l.val = 0 →
              ∃ S : Finset (Fin r), S.card ≤ 8 * max 2 (smoothOrder p + d) ∧
                ∀ k : Fin r, k ∉ S → w (.hiddenW l i k) = 0) →
            ∀ (k : Fin r),
              activeParamCost (unrollWeightVec w (L - 1) (Nat.sub_lt hL zero_lt_one) k) ≤ P) →
          ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
            ∃ (c_err c_w : ℝ) (N₀ : ℕ), 0 < c_err ∧ 0 < c_w ∧ 2 ≤ N₀ ∧
              ∀ (n r_n : ℕ), N₀ ≤ n → (n : ℝ) ^ ((D + 1) * P + M_w) ≤ (r_n : ℝ) →
                ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
                  (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n),
                  IsUniformWeightInit μ
                    (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ)))) B w0 →
                  IsUniformPruneLaw μ r mask → IndepFun w0 mask μ →
                  ∃ (goodEvent : Set Ω) (wStar : Ω → Fin r_n → ℝ), MeasurableSet goodEvent ∧
                    μ.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
                    Measurable wStar ∧ (∀ ω, ∑ k : Fin r_n, (wStar ω k) ^ 2 ≤
                      c_w * (n : ℝ) ^ ((D + 1) * P + K_w + M_w) / (r_n : ℝ)) ∧
                    (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d α, |∑ k : Fin r_n,
                      wStar ω k * evalLayerNet (pruneProj (mask ω) (w0 ω)) (L - 1) k x - m x| ≤
                        c_err * (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ)))) := by
  let αbar : ℝ := α + 1; have hαbar1 : 1 ≤ αbar := by dsimp [αbar]; linarith
  have hcube_sub : closedCube d α ⊆ halfOpenCube d αbar := fun x hx i ↦
    ⟨by dsimp [αbar]; linarith [(hx i).1], by dsimp [αbar]; linarith [(hx i).2]⟩
  obtain ⟨B_sub, hBsub1, hle1_all⟩ := le1_sigmoid_subnetwork_approx_sparse hd hp
  refine ⟨B_sub, 4 * αbar, (d : ℝ) + 1, hBsub1, by positivity, by positivity,
    fun B c4 hB hc4 {dStar L r D K_w M_w P C} hdStar hC hL hL_log hr hD_ge hKw_ge hMw_ge hMw_gt
      hP_unroll {m} hm ↦ ?_⟩
  have hr1 : 1 ≤ r := by
    exact_mod_cast (by nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd] : (1 : ℝ) ≤ (r : ℝ))
  obtain ⟨c_out, c_err₁, K₀, hc_out_pos, hc_err1_pos, hK02, hle1⟩ :=
    hle1_all hC hαbar1 hL (clog_smoothOrder_add_le_of_ceil_logb_le hd hp hL_log)
      (four_mul_add_mul_smoothOrder_le hp hr) hm
  have hB1 : 1 ≤ B := hBsub1.trans hB
  have hc4_1 : 1 ≤ c4 := (by dsimp [αbar]; linarith : (1 : ℝ) ≤ 4 * αbar).trans hc4
  let δ_M : ℝ := (M_w : ℝ) - (d : ℝ) / (2 * p + (dStar : ℝ))
  let θ := δ_M / (2 * ((P + 2 : ℕ) : ℝ))
  let C_u := 16 * 2 ^ d * (L : ℝ) * (r : ℝ) ^ (L + 1) * (4 * c4) ^ P
  let M₀ := max ⌈(K₀ : ℝ) ^ (2 * p + (dStar : ℝ))⌉₊ (max ⌈B ^ (2 * p + (dStar : ℝ))⌉₊
    (max ⌈2 * (r : ℝ) * 2 ^ d⌉₊ (max r ⌈(C_u * θ⁻¹ ^ (P + 2)) ^ (2 / δ_M)⌉₊)))
  let C_tree : ℝ := (d + 1 : ℝ) * αbar * (2 * (r : ℝ) + 1) ^ (L - 1) * B ^ (L - 1)
  let c_err : ℝ := c_err₁ + (r : ℝ) * 2 ^ (smoothOrder p + 2 * d) * c_out * C_tree
  let c_w : ℝ := 2 * (r : ℝ) * 2 ^ (2 * smoothOrder p + 3 * d) * c_out ^ 2
  refine ⟨c_err, c_w, M₀ + 3, by dsimp [c_err, C_tree]; positivity, by dsimp [c_w]; positivity,
    by omega, fun n r_n hn hr_n Ω _ μ w0 mask hw0 hmask hind ↦ ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hle : M₀ ≤ n := by omega
  simp only [M₀, max_le_iff] at hle
  obtain ⟨K_tilde, hK0_le, hKpos, hKge, hKle, hIn_bd, hBA, hA_pos, hlog_ge1, hγ_le1⟩ :=
    le16_k_setup hdStar hp hαbar1 hB1 hc4 hK02 hn3 ((Nat.le_ceil _).trans (Nat.cast_le.mpr hle.1))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hle.2.1))
  obtain ⟨wSub, hw_inW, hw_inB, hw_hidW, hw_hidB, hw_out, hw_sp, hm_approx⟩ :=
    hle1 K_tilde hK0_le
  obtain ⟨I_n, N_n, hrn_pos, hrn_nat_pos, hr_le_rn, hTcopy_bd, h2T_le_n, hIn_pos, hIn_ge,
      hU_rn, hUmax_bd, heps_le_B, hqpow_le_exp⟩ := le16_in_setup hL hr1 hMw_ge
    (sub_pos.mpr hMw_gt) hB1 hc4_1 hn3 hlog_ge1 hγ_le1 hBA hA_pos hKpos hKle
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hle.2.2.1)) hle.2.2.2.1
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hle.2.2.2.2)) hr_n
  exact le16_construct_from_data hp hL (Nat.sub_lt hL zero_lt_one) hr1 hr_le_rn hαbar1 hcube_sub
    hB1 hBA hA_pos hc_out_pos hc_err1_pos (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    hrn_pos hrn_nat_pos hD_ge hKw_ge hKpos hKge hKle hTcopy_bd h2T_le_n hIn_pos hIn_ge hU_rn
    hUmax_bd heps_le_B hqpow_le_exp hIn_bd wSub hw_inW hw_inB
    (fun s l i k ↦ (hw_hidW s l i k).trans hB) (fun s l i ↦ (hw_hidB s l i).trans hB)
    hw_out (fun s k ↦ hP_unroll (wSub s) (hw_sp s) k) hm_approx μ w0 mask hw0 hmask hind

/-- Lemma 16 (, Section 5.8): under manifold scaling
`A_n = c4 * log n * n^{1/(2p+d*)}` for any `1 ≤ dStar ≤ d`, random uniform initialization and
independent uniform `r`-subset pruning yield measurable random output weights `wStar`
approximating `m` on `[-α, α]^d` within `c_err * n^{-p/(2p+d*)}` under width threshold
`n^{4 * L * r^{L-1} * (d + 1) + 1} ≤ r_n` with squared `ℓ²` norm bound
`c_w * n^{4 * L * r^{L-1} * (d + 1) + 4} / r_n` outside an event of probability at most
`n^{c_fail} * exp(-(log n)^2)`. -/
theorem le16_approx_and_weight_bound {d : ℕ} {p α : ℝ} (hd : 1 ≤ d) (hp : 0 < p) (hα : 0 < α) :
    ∃ (B₀ c4₀ c_fail : ℝ), 1 ≤ B₀ ∧ 0 < c4₀ ∧ 0 < c_fail ∧
      ∀ B c4 : ℝ, B₀ ≤ B → c4₀ ≤ c4 →
        ∀ {dStar L r : ℕ} {C : ℝ}, 1 ≤ dStar → dStar ≤ d → 0 < C → 1 ≤ L →
          Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L → 4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ) →
          ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
            ∃ (c_err c_w : ℝ) (N₀ : ℕ), 0 < c_err ∧ 0 < c_w ∧ 2 ≤ N₀ ∧
              ∀ (n r_n : ℕ), N₀ ≤ n → (n : ℝ) ^ (4 * L * r ^ (L - 1) * (d + 1) + 1) ≤ (r_n : ℝ) →
                ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
                  (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n),
                  IsUniformWeightInit μ
                    (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ)))) B w0 →
                  IsUniformPruneLaw μ r mask → IndepFun w0 mask μ →
                  ∃ (goodEvent : Set Ω) (wStar : Ω → Fin r_n → ℝ), MeasurableSet goodEvent ∧
                    μ.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
                    Measurable wStar ∧ (∀ ω, ∑ k : Fin r_n, (wStar ω k) ^ 2 ≤
                      c_w * (n : ℝ) ^ (4 * L * r ^ (L - 1) * (d + 1) + 4) / (r_n : ℝ)) ∧
                    (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d α, |∑ k : Fin r_n,
                      wStar ω k * evalLayerNet (pruneProj (mask ω) (w0 ω)) (L - 1) k x - m x| ≤
                        c_err * (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ)))) := by
  obtain ⟨B₀, c4₀, c_fail, hB0, hc40, hcf, hcore⟩ := le16_core hd hp hα
  refine ⟨B₀, c4₀, c_fail, hB0, hc40, hcf,
    fun B c4 hB hc4 {dStar L r C} hdStar hdStar_le hC hL hL_log hr {m} hm ↦ ?_⟩
  have hqlt : (smoothOrder p : ℝ) < p := smoothOrder_lt hp
  have hdStar1r : (1 : ℝ) ≤ (dStar : ℝ) := by exact_mod_cast hdStar
  rcases (by omega : d = 1 ∨ 2 ≤ d) with hd1 | hd2
  · have hd1r : (d : ℝ) = 1 := by exact_mod_cast hd1
    have hdStar1 : (dStar : ℝ) = 1 := by exact_mod_cast (by omega : dStar = 1)
    have hr1 : 1 ≤ r := by exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (r : ℝ))
    have hexp1 : (3 + 1) * (L * r ^ (L - 1) * (d + 1)) + 1 =
        4 * L * r ^ (L - 1) * (d + 1) + 1 := by ring
    have hexp2 : (3 + 1) * (L * r ^ (L - 1) * (d + 1)) + 3 + 1 =
        4 * L * r ^ (L - 1) * (d + 1) + 4 := by ring
    simpa only [hexp1, hexp2] using
      hcore B c4 hB hc4 (D := 3) (K_w := 3) (M_w := 1) (P := L * r ^ (L - 1) * (d + 1))
        hdStar hC hL hL_log hr ((div_le_iff₀ (by positivity)).mpr (by push_cast; linarith))
        ((div_le_iff₀ (by positivity)).mpr (by push_cast; linarith)) le_rfl
        (by rw [Nat.cast_one, div_lt_one (by positivity)]; linarith)
        (fun w _ k ↦ (activeParamCost_le_treeParamCost _).trans
          ((treeParamCost_le hd hr1 (L - 1)).trans_eq (by rw [Nat.sub_add_cancel hL]))) hm
  · have hL2 : 2 ≤ L := two_le_of_ceil_logb_le hp hL_log (by omega)
    let M : ℕ := smoothOrder p + d
    have hmaxM : max 2 (smoothOrder p + d) = M := max_eq_right (by omega)
    have h4M : 4 * M ^ 2 + 1 ≤ r := by
      have hMr : (M : ℝ) < p + (d : ℝ) := by dsimp [M]; push_cast; linarith
      have : 4 * M ^ 2 < r :=
        Nat.cast_lt (α := ℝ).mp (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M])
      omega
    have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    obtain ⟨c_err, c_w, N₀, hc_err, hc_w, hN0, hmain⟩ :=
      hcore B c4 hB hc4 (D := 2 * d) (K_w := 3 * d) (M_w := d)
        (P := sparseTreeCost d r (8 * M) (L - 1)) hdStar hC hL hL_log hr
        ((div_le_iff₀ (by positivity)).mpr (by push_cast; nlinarith))
        ((div_le_iff₀ (by positivity)).mpr (by push_cast; nlinarith)) hd
        ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
        (fun w hsp k ↦ activeParamCost_unrollWeightVec_le hL2 w
          (fun i ↦ by simpa only [hmaxM] using hsp ⟨0, by omega⟩ i rfl)
          (L - 1) (Nat.sub_lt hL zero_lt_one) k) hm
    have hbud := sparseTreeCost_budget_le hd2 (by omega : d ≤ M) hL2 h4M
    refine ⟨c_err, c_w, N₀, hc_err, hc_w, hN0, fun n r_n hn hr_n Ω _ μ w0 mask hw0 hmask hind ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    obtain ⟨goodEvent, wStar, hgood_m, hfail, hwStar_m, hwStar_sq, happrox⟩ :=
      hmain n r_n hn ((pow_le_pow_right₀ hn1 (by omega)).trans hr_n) μ w0 mask hw0 hmask hind
    exact ⟨goodEvent, wStar, hgood_m, hfail, hwStar_m, fun ω ↦ (hwStar_sq ω).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) hc_w.le)
        (Nat.cast_nonneg r_n)), happrox⟩

/-- Lemma 2 (, Section 5.1): Euclidean specialization (`dStar = d`) of
`le16_approx_and_weight_bound`, with width threshold exponent `4 * L * r ^ (L - 1) * (d + 1) + 1`
and squared `ℓ²` weight norm exponent `4 * L * r ^ (L - 1) * (d + 1) + 4`. -/
theorem le2_approx_and_weight_bound {d : ℕ} {p α : ℝ} (hd : 1 ≤ d) (hp : 0 < p) (hα : 0 < α) :
    ∃ (B₀ c4₀ c_fail : ℝ), 1 ≤ B₀ ∧ 0 < c4₀ ∧ 0 < c_fail ∧
      ∀ B c4 : ℝ, B₀ ≤ B → c4₀ ≤ c4 →
        ∀ {L r : ℕ} {C : ℝ}, 0 < C → 1 ≤ L →
          Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L → 4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ) →
          ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
            ∃ (c_err c_w : ℝ) (N₀ : ℕ), 0 < c_err ∧ 0 < c_w ∧ 2 ≤ N₀ ∧
              ∀ (n r_n : ℕ), N₀ ≤ n → (n : ℝ) ^ (4 * L * r ^ (L - 1) * (d + 1) + 1) ≤ (r_n : ℝ) →
                ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
                  (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n),
                  IsUniformWeightInit μ
                    (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (d : ℝ)))) B w0 →
                  IsUniformPruneLaw μ r mask → IndepFun w0 mask μ →
                  ∃ (goodEvent : Set Ω) (wStar : Ω → Fin r_n → ℝ), MeasurableSet goodEvent ∧
                    μ.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
                    Measurable wStar ∧ (∀ ω, ∑ k : Fin r_n, (wStar ω k) ^ 2 ≤
                      c_w * (n : ℝ) ^ (4 * L * r ^ (L - 1) * (d + 1) + 4) / (r_n : ℝ)) ∧
                    (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d α, |∑ k : Fin r_n,
                      wStar ω k * evalLayerNet (pruneProj (mask ω) (w0 ω)) (L - 1) k x - m x| ≤
                        c_err * (n : ℝ) ^ (-p / (2 * p + (d : ℝ)))) := by
  obtain ⟨B₀, c4₀, c_fail, hB0, hc40, hcf, h16⟩ := le16_approx_and_weight_bound hd hp hα
  exact ⟨B₀, c4₀, c_fail, hB0, hc40, hcf, fun B c4 hB hc4 {_ _ _} hC hL hL_log hr {_} hm ↦
    h16 B c4 hB hc4 hd le_rfl hC hL hL_log hr hm⟩

end MainApproxLemmas

end Papers.arxiv_2608_25743
