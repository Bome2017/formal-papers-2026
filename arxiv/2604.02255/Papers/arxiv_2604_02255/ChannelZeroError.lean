module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ShannonPower
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Log

/-!
# Confusability Graphs, Zero-Error Capacity, and Typewriter Packet Codes

Formalization of the zero-error coding foundations, confusability graphs, one-sided typewriter
channels, $C_5$ slope code, $C_6$ parity schedule, overlapping independent sets, and base-$q$
packet digitization from Merve Karakas, Osama Hanna, Lin F. Yang, and Christina Fragouli,
*"Best-Arm Identification with Noisy Actuation"*, `arXiv:2604.02255v1`
(`isit2026/isit_version.tex`, Sections 2.3–2.4 and 4–5).

## Main declarations

- **Output supports, confusability graphs, and zero-error block codes**:
  `outputSupport`, `confusabilityGraph`, `BlockCode`, `IsZeroErrorCode`,
  `IsZeroErrorCode.enc_injective`, `IsZeroErrorCode.isIndepSet_range`,
  `IsZeroErrorCode.card_le_indepNum`, `exists_zeroErrorCode_of_isIndepSet`,
  `nonempty_zeroErrorCode_iff_le_indepNum`.
- **Minimal blocklength, zero-error capacity, and zero-capacity dichotomy**:
  `minBlocklength`, `zeroErrorCapacity`, `tendsto_zeroErrorCapacity`,
  `zeroErrorCapacity_eq_zero_iff`.
- **One-sided typewriter channel and cycle confusability graphs**:
  `typewriterChannel`, `confusabilityGraph_typewriterChannel`.
- **$C_5$ slope code and even-cycle zero-error capacities**:
  `cycleFiveSlopeMap`, `cycleFiveSlopeDecode`, `cycleFiveSlopeCode`,
  `isZeroErrorCode_cycleFiveSlopeCode`, `zeroErrorCapacity_cycleGraph_five`,
  `minBlocklength_cycleGraph_five`, `indepNum_strongPow_cycleGraph_two_mul`,
  `shannonCapacity_cycleGraph_two_mul`, `zeroErrorCapacity_cycleGraph_two_mul`,
  `indepNum_cycleGraph_six`, `minBlocklength_cycleGraph_six`.
- **Independent-set decoding, $C_6$ parity schedule, overlapping sets, and packet digitization**:
  `exists_indSet_decoder`, `evenParitySet`, `oddParitySet`, `parityDecode`,
  `parityDecode_eq_of_mem_outputSupport`, `cycleFiveOverlappingSets`,
  `digitizeBlockCode`, `isZeroErrorCode_digitizeBlockCode`,
  `digitizeScheduleCode`, `isZeroErrorCode_digitizeScheduleCode`,
  `cycleFivePlanPacketCode`, `isZeroErrorCode_cycleFivePlanPacketCode`,
  `cycleSixPlanPacketCode`, `isZeroErrorCode_cycleSixPlanPacketCode`.

## Source correspondence

- `isit2026/isit_version.tex` (`arXiv:2604.02255v1`):
  - Section `\label{sec:zero-error-prelim}`: `outputSupport`, `confusabilityGraph`,
    `BlockCode`, `IsZeroErrorCode`, `nonempty_zeroErrorCode_iff_le_indepNum`,
    `minBlocklength`, `zeroErrorCapacity`, `tendsto_zeroErrorCapacity`,
    `zeroErrorCapacity_eq_zero_iff`.
  - Section `\label{sec:typewriter}`: `typewriterChannel`,
    `confusabilityGraph_typewriterChannel`.
  - Lemma 2 and Corollary 2:
    `cycleFiveSlopeCode`, `isZeroErrorCode_cycleFiveSlopeCode`,
    `zeroErrorCapacity_cycleGraph_five`, `minBlocklength_cycleGraph_five`,
    `zeroErrorCapacity_cycleGraph_two_mul`, `minBlocklength_cycleGraph_six`.
  - Lemma 3, Lemma 4, and
    Subsection `\label{subsec:overlapping-indsets}`: `exists_indSet_decoder`, `evenParitySet`,
    `oddParitySet`, `parityDecode_eq_of_mem_outputSupport`, `cycleFiveOverlappingSets`.
  - Corollary 3 (`\label{cor:PSE-C5C6}`, coding constructions): `digitizeBlockCode`,
    `digitizeScheduleCode`, `cycleFivePlanPacketCode`, `cycleSixPlanPacketCode`.

## Formalization Notes

None in the coding-theoretic definitions and results formalized in this module.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology
open Filter SimpleGraph InformationTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Output Supports, Confusability Graphs, and Zero-Error Block Codes -/

section ConfusabilityAndCodes

variable {X Y : Type*}

/-- Output support $\mathcal{Y}(x) = \{y \in \mathcal{Y} : W(y \mid x) > 0\}$ of a discrete
memoryless channel `W` at input symbol `x`. -/
def outputSupport (W : DiscreteChannel X Y) (x : X) : Set Y :=
  {y : Y | 0 < W x y}

/-- Definitional unfolding of `outputSupport`. -/
lemma outputSupport_def (W : DiscreteChannel X Y) (x : X) :
    outputSupport W x = {y : Y | 0 < W x y} := rfl

/-- Membership characterization for `outputSupport`. -/
@[simp, grind =]
theorem mem_outputSupport_iff {W : DiscreteChannel X Y} {x : X} {y : Y} :
    y ∈ outputSupport W x ↔ 0 < W x y := Iff.rfl

/-- Every input symbol `x` of a discrete channel `W` has nonempty output support. -/
theorem outputSupport_nonempty (W : DiscreteChannel X Y) (x : X) :
    (outputSupport W x).Nonempty := by
  obtain ⟨y, hy⟩ := (W x).support_nonempty
  exact ⟨y, pos_iff_ne_zero.mpr ((PMF.mem_support_iff (W x) y).mp hy)⟩

/-- Confusability graph $G = (V, E)$ of a discrete channel `W : DiscreteChannel X Y` on vertex
set `X`, where distinct inputs `x ≠ x'` are adjacent iff their output supports intersect. -/
def confusabilityGraph (W : DiscreteChannel X Y) : SimpleGraph X where
  Adj x x' := x ≠ x' ∧ ¬ Disjoint (outputSupport W x) (outputSupport W x')
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `confusabilityGraph`. -/
lemma confusabilityGraph_def (W : DiscreteChannel X Y) (x x' : X) :
    (confusabilityGraph W).Adj x x' ↔
      (x ≠ x' ∧ ¬ Disjoint (outputSupport W x) (outputSupport W x')) := Iff.rfl

/-- Explicit witness characterization of adjacency in `confusabilityGraph W`. -/
@[simp, grind =]
theorem confusabilityGraph_adj {W : DiscreteChannel X Y} {x x' : X} :
    (confusabilityGraph W).Adj x x' ↔ x ≠ x' ∧ ∃ y : Y, 0 < W x y ∧ 0 < W x' y := by
  simp [confusabilityGraph_def, Set.not_disjoint_iff, mem_outputSupport_iff]

/-- A deterministic length-`n` block code for message type `M` over input alphabet `X` and
output alphabet `Y`, consisting of an encoder `enc` and a decoder `dec`. -/
@[ext]
structure BlockCode (X Y : Type*) (n : ℕ) (M : Type*) where
  /-- Encoder mapping messages to length-`n` input packets. -/
  enc : M → (Fin n → X)
  /-- Decoder mapping length-`n` channel output sequences back to messages. -/
  dec : (Fin n → Y) → M

/-- Zero-error decoding predicate for a block code `c : BlockCode X Y n M` over discrete
memoryless channel `W`: for every message `m : M` and every output word `y` whose symbols
all lie in the output supports of `c.enc m`, `c.dec y = m`. -/
def IsZeroErrorCode (W : DiscreteChannel X Y) {n : ℕ} {M : Type*}
    (c : BlockCode X Y n M) : Prop :=
  ∀ (m : M) (y : Fin n → Y),
    (∀ i : Fin n, y i ∈ outputSupport W (c.enc m i)) → c.dec y = m

/-- Definitional unfolding of `IsZeroErrorCode`. -/
lemma isZeroErrorCode_def (W : DiscreteChannel X Y) {n : ℕ} {M : Type*}
    (c : BlockCode X Y n M) :
    IsZeroErrorCode W c ↔ ∀ (m : M) (y : Fin n → Y),
      (∀ i : Fin n, y i ∈ outputSupport W (c.enc m i)) → c.dec y = m := Iff.rfl

/-- Positive-probability outputs under `dmcExtend n W` correspond coordinatewise to
`outputSupport W`. -/
theorem pos_dmcExtend_iff {W : DiscreteChannel X Y} {n : ℕ} {u : Fin n → X} {y : Fin n → Y} :
    0 < dmcExtend n W u y ↔ ∀ i : Fin n, y i ∈ outputSupport W (u i) := by
  rw [dmcExtend_apply, PMF.pi_apply, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp [pos_iff_ne_zero]

/-- Zero-error decoding restated directly in terms of `dmcExtend n W`. -/
theorem IsZeroErrorCode.dec_eq_of_pos_dmcExtend {W : DiscreteChannel X Y} {n : ℕ} {M : Type*}
    {c : BlockCode X Y n M} (hc : IsZeroErrorCode W c) {m : M} {y : Fin n → Y}
    (hy : 0 < dmcExtend n W (c.enc m) y) : c.dec y = m :=
  hc m y (pos_dmcExtend_iff.mp hy)

/-- The encoder of any zero-error block code is injective. -/
theorem IsZeroErrorCode.enc_injective {W : DiscreteChannel X Y} {n : ℕ} {M : Type*}
    {c : BlockCode X Y n M} (hc : IsZeroErrorCode W c) : Function.Injective c.enc := by
  intro m₁ m₂ h
  let y : Fin n → Y := fun i ↦ (outputSupport_nonempty W (c.enc m₁ i)).choose
  have hy₁ : ∀ i : Fin n, y i ∈ outputSupport W (c.enc m₁ i) :=
    fun i ↦ (outputSupport_nonempty W (c.enc m₁ i)).choose_spec
  have hy₂ : ∀ i : Fin n, y i ∈ outputSupport W (c.enc m₂ i) := by
    intro i; rw [← h]; exact hy₁ i
  exact (hc m₁ y hy₁).symm.trans (hc m₂ y hy₂)

/-- The range of the encoder of a zero-error block code is an independent set in the `n`-fold
strong power of `confusabilityGraph W`. -/
theorem IsZeroErrorCode.isIndepSet_range {W : DiscreteChannel X Y} {n : ℕ} {M : Type*}
    {c : BlockCode X Y n M} (hc : IsZeroErrorCode W c) :
    ((confusabilityGraph W).strongPow n).IsIndepSet (Set.range c.enc) := by
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne hadj
  rw [strongPow_adj] at hadj
  have hcoord : ∀ i : Fin n, ∃ y : Y,
      y ∈ outputSupport W (c.enc m₁ i) ∧ y ∈ outputSupport W (c.enc m₂ i) := by
    intro i
    rcases hadj.2 i with heq | hadji
    · obtain ⟨y, hy⟩ := outputSupport_nonempty W (c.enc m₁ i)
      exact ⟨y, hy, heq ▸ hy⟩
    · obtain ⟨_, y, hy₁, hy₂⟩ := confusabilityGraph_adj.mp hadji
      exact ⟨y, hy₁, hy₂⟩
  let y : Fin n → Y := fun i ↦ (hcoord i).choose
  have hm₁ : c.dec y = m₁ := hc m₁ y fun i ↦ (hcoord i).choose_spec.1
  have hm₂ : c.dec y = m₂ := hc m₂ y fun i ↦ (hcoord i).choose_spec.2
  exact hne (congrArg c.enc (hm₁.symm.trans hm₂))

/-- Any zero-error block code on a finite message type `M` satisfies
`Fintype.card M ≤ ((confusabilityGraph W).strongPow n).indepNum`. -/
theorem IsZeroErrorCode.card_le_indepNum [Finite X] {M : Type*} [Fintype M]
    {W : DiscreteChannel X Y} {n : ℕ} {c : BlockCode X Y n M} (hc : IsZeroErrorCode W c) :
    Fintype.card M ≤ ((confusabilityGraph W).strongPow n).indepNum := by
  classical
  let S : Finset (Fin n → X) := Finset.univ.image c.enc
  have hS_ind : ((confusabilityGraph W).strongPow n).IsIndepSet (S : Set (Fin n → X)) := by
    simpa [S] using hc.isIndepSet_range
  have hcard : S.card = Fintype.card M := by
    rw [Finset.card_image_of_injective _ hc.enc_injective, Finset.card_univ]
  simpa [hcard] using hS_ind.card_le_indepNum

/-- Conversely, any injective map `enc : M → (Fin n → X)` whose range is an independent set in
`(confusabilityGraph W).strongPow n` extends to a zero-error `BlockCode X Y n M`
when `M` is nonempty. -/
theorem exists_zeroErrorCode_of_isIndepSet {M : Type*} [Nonempty M]
    {W : DiscreteChannel X Y} {n : ℕ} {enc : M → (Fin n → X)} (henc : Function.Injective enc)
    (hind : ((confusabilityGraph W).strongPow n).IsIndepSet (Set.range enc)) :
    ∃ c : BlockCode X Y n M, c.enc = enc ∧ IsZeroErrorCode W c := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  let dec : (Fin n → Y) → M := fun y ↦
    if h : ∃ m : M, ∀ i : Fin n, y i ∈ outputSupport W (enc m i) then h.choose else m₀
  refine ⟨⟨enc, dec⟩, rfl, fun m y hy ↦ ?_⟩
  have hex : ∃ m' : M, ∀ i : Fin n, y i ∈ outputSupport W (enc m' i) := ⟨m, hy⟩
  dsimp only [dec]
  rw [dite_eq_left hex]
  by_contra hne
  have hadj : ((confusabilityGraph W).strongPow n).Adj (enc hex.choose) (enc m) := by
    refine strongPow_adj.mpr ⟨fun heq ↦ hne (henc heq), fun i ↦ ?_⟩
    by_cases hi : enc hex.choose i = enc m i
    · exact Or.inl hi
    · exact Or.inr (confusabilityGraph_adj.mpr ⟨hi, y i, hex.choose_spec i, hy i⟩)
  exact hind ⟨hex.choose, rfl⟩ ⟨m, rfl⟩ (fun heq ↦ hne (henc heq)) hadj

/-- Equivalence between the existence of a length-`n` zero-error code for `M` and the
independence-number bound `Fintype.card M ≤ ((confusabilityGraph W).strongPow n).indepNum`. -/
theorem nonempty_zeroErrorCode_iff_le_indepNum [Finite X] {M : Type*} [Fintype M] [Nonempty M]
    (W : DiscreteChannel X Y) (n : ℕ) :
    (∃ c : BlockCode X Y n M, IsZeroErrorCode W c) ↔
      Fintype.card M ≤ ((confusabilityGraph W).strongPow n).indepNum := by
  classical
  refine ⟨fun ⟨_, hc⟩ ↦ hc.card_le_indepNum, fun hcard ↦ ?_⟩
  obtain ⟨S, hS⟩ := ((confusabilityGraph W).strongPow n).exists_isNIndepSet_indepNum
  have hle : Fintype.card M ≤ S.card := by simpa [hS.card_eq] using hcard
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hT_ind : ((confusabilityGraph W).strongPow n).IsIndepSet (T : Set (Fin n → X)) :=
    hS.isIndepSet.mono (Finset.coe_subset.mpr hTS)
  let e : M ≃ T := Fintype.equivOfCardEq (by simp [hTcard])
  let enc : M → (Fin n → X) := fun m ↦ (e m).1
  have henc : Function.Injective enc := fun m₁ m₂ h ↦ e.injective (Subtype.ext h)
  have hrange : Set.range enc ⊆ (T : Set (Fin n → X)) := by
    rintro _ ⟨m, rfl⟩; exact (e m).2
  obtain ⟨c, _, hc⟩ := exists_zeroErrorCode_of_isIndepSet henc (hT_ind.mono hrange)
  exact ⟨c, hc⟩

end ConfusabilityAndCodes

/-! ### 2. Minimal Blocklength, Zero-Error Capacity, and the Zero-Capacity Dichotomy -/

section ZeroErrorCapacity

variable {V : Type*}

/-- Minimal zero-error blocklength
$n^\star(k) = \min\{n \in \mathbb{N} : \alpha(G^{\boxtimes n}) \ge k\}$
needed to convey `k` messages over a channel with confusability graph `G`. -/
noncomputable def minBlocklength (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | k ≤ (G.strongPow n).indepNum}

/-- Definitional unfolding of `minBlocklength`. -/
lemma minBlocklength_def (G : SimpleGraph V) (k : ℕ) :
    minBlocklength G k = sInf {n : ℕ | k ≤ (G.strongPow n).indepNum} := rfl

/-- Shannon's zero-error capacity $C_0(G) = \log_2 \Theta(G)$ in bits per channel use. -/
noncomputable def zeroErrorCapacity (G : SimpleGraph V) : ℝ :=
  Real.logb 2 G.shannonCapacity

/-- Definitional unfolding of `zeroErrorCapacity`. -/
lemma zeroErrorCapacity_def (G : SimpleGraph V) :
    zeroErrorCapacity G = Real.logb 2 G.shannonCapacity := rfl

/-- Nonnegativity of `zeroErrorCapacity G` on any nonempty finite graph. -/
theorem zeroErrorCapacity_nonneg [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 ≤ zeroErrorCapacity G :=
  Real.logb_nonneg (by norm_num) G.one_le_shannonCapacity

/-- Asymptotic Fekete characterization
$C_0(G) = \lim_{n \to \infty} \frac{1}{n} \log_2 \alpha(G^{\boxtimes n})$
on any nonempty finite graph `G`. -/
theorem tendsto_zeroErrorCapacity [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb 2 ((G.strongPow n).indepNum : ℝ))
      atTop (𝓝 (zeroErrorCapacity G)) := by
  have hθ_pos : 0 < G.shannonCapacity := zero_lt_one.trans_le G.one_le_shannonCapacity
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) G.shannonCapacity :=
    (Real.continuousAt_log hθ_pos.ne').div_const (Real.log 2)
  have hlim := hcont.tendsto.comp G.tendsto_indepNum_strongPow_rpow_shannonCapacity
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hind_pos : (0 : ℝ) < ((G.strongPow n).indepNum : ℝ) := by
    have : Nonempty (Fin n → V) := ⟨fun _ ↦ Classical.arbitrary V⟩
    exact_mod_cast (G.strongPow n).one_le_indepNum
  dsimp only [Function.comp_def]
  rw [Real.logb_rpow_eq_mul_logb_of_pos hind_pos]

/-- Characterization of when zero-error communication is impossible: for a nonempty finite graph
`G`, $C_0(G) = 0 \iff \forall n,\, \alpha(G^{\boxtimes n}) = 1 \iff G = \top$. -/
theorem zeroErrorCapacity_eq_zero_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    zeroErrorCapacity G = 0 ↔ G = ⊤ := by
  classical
  constructor
  · intro h0
    by_contra hne
    obtain ⟨u, v, huv, hna⟩ := ne_top_iff_exists_not_adj.mp hne
    have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hna
      · exact fun h ↦ hna h.symm
      · exact absurd rfl hxy
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have h2_le_ind : (2 : ℝ) ≤ (G.indepNum : ℝ) := by
      exact_mod_cast (hcard ▸ hind.card_le_indepNum)
    have h2_le_cap : (2 : ℝ) ≤ G.shannonCapacity := h2_le_ind.trans G.indepNum_le_shannonCapacity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : (1 : ℝ) ≤ zeroErrorCapacity G := by
      rw [zeroErrorCapacity_def, Real.logb, ← div_self hlog2_pos.ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h2_le_cap) hlog2_pos.le
    linarith
  · rintro rfl
    rw [zeroErrorCapacity_def, shannonCapacity_top, Real.logb_one]

/-- Equivalence between $C_0(G) = 0$ and $\alpha(G^{\boxtimes n}) = 1$
for all $n \in \mathbb{N}$. -/
theorem zeroErrorCapacity_eq_zero_iff_forall_indepNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    zeroErrorCapacity G = 0 ↔ ∀ n : ℕ, (G.strongPow n).indepNum = 1 := by
  classical
  rw [zeroErrorCapacity_eq_zero_iff]
  constructor
  · rintro rfl n
    have htop : (⊤ : SimpleGraph V).strongPow n = ⊤ := by
      ext u v
      simp only [strongPow_adj, top_adj, ne_eq, and_iff_left_iff_imp]
      intro _ i
      exact em (u i = v i)
    have hne : Nonempty (Fin n → V) := ⟨fun _ ↦ Classical.arbitrary V⟩
    rw [htop, indepNum_top_of_nonempty]
  · intro hall
    have h1 : G.indepNum = 1 := by
      simpa [indepNum_eq_of_iso (Iso.strongPowOne G)] using hall 1
    by_contra hne
    obtain ⟨u, v, huv, hna⟩ := ne_top_iff_exists_not_adj.mp hne
    have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hna
      · exact fun h ↦ hna h.symm
      · exact absurd rfl hxy
    have h2 : 2 ≤ G.indepNum := by
      simpa [Finset.card_pair huv] using hind.card_le_indepNum
    omega

end ZeroErrorCapacity

/-! ### 3. One-Sided Typewriter Channel and Cycle Confusability Graphs -/

section TypewriterChannel

/-- The one-sided typewriter channel over alphabet `Fin K` with transition error probability
`ε ∈ [0, 1]`: for `K ≥ 2`, input `x` maps to `x` with probability `1 - ε` and to `x + 1`
(modulo `K`) with probability `ε`. -/
noncomputable def typewriterChannel (K : ℕ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    DiscreteChannel (Fin K) (Fin K) :=
  match K with
  | 0 => fun x ↦ x.elim0
  | 1 => fun _ ↦ PMF.pure 0
  | _ + 2 => fun x ↦
    (PMF.pure x).mix
      (a := Real.toNNReal (1 - ε))
      (b := Real.toNNReal ε)
      (by ext; simp [Real.coe_toNNReal _ (sub_nonneg.mpr hε₁), Real.coe_toNNReal _ hε₀])
      (PMF.pure (x + 1))

/-- Pointwise evaluation of `typewriterChannel (K + 2) ε hε₀ hε₁`. -/
@[simp, grind =]
theorem typewriterChannel_apply_succ_succ (K : ℕ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (x y : Fin (K + 2)) :
    typewriterChannel (K + 2) ε hε₀ hε₁ x y =
      ENNReal.ofReal (1 - ε) * (PMF.pure x y) + ENNReal.ofReal ε * (PMF.pure (x + 1) y) := by
  dsimp only [typewriterChannel]
  rw [PMF.mix_apply, ENNReal.ofReal_eq_coe_nnreal, ENNReal.ofReal_eq_coe_nnreal,
    Real.toNNReal_of_nonneg (sub_nonneg.mpr hε₁), Real.toNNReal_of_nonneg hε₀]

/-- For `ε ∈ (0, 1)`, the output support of `typewriterChannel (K + 2) ε` at `x` is
`{x, x + 1}`. -/
theorem mem_outputSupport_typewriterChannel_succ_succ (K : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (x y : Fin (K + 2)) :
    y ∈ outputSupport (typewriterChannel (K + 2) ε hε₀.le hε₁.le) x ↔ y = x ∨ y = x + 1 := by
  rw [mem_outputSupport_iff, typewriterChannel_apply_succ_succ]
  have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - ε) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hε₁)
  have h2 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε₀
  by_cases hyx : y = x
  · subst hyx
    simp [h1]
  · by_cases hyx1 : y = x + 1
    · subst hyx1
      simp [h2, hyx]
    · simp [hyx, hyx1]

/-- For `K ≥ 2` and `0 < ε < 1`, the output support of `typewriterChannel K ε` at `x` is
`{x, x + 1}`. -/
theorem mem_outputSupport_typewriterChannel_iff {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (x y : Fin K) :
    y ∈ outputSupport (typewriterChannel K ε hε₀.le hε₁.le) x ↔ y = x ∨ y = x + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  exact mem_outputSupport_typewriterChannel_succ_succ m hε₀ hε₁ x y

/-- For every `K : ℕ` and `ε ∈ (0, 1)`, the confusability graph of `typewriterChannel K ε`
is the undirected `K`-cycle `SimpleGraph.cycleGraph K`. -/
theorem confusabilityGraph_typewriterChannel (K : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    confusabilityGraph (typewriterChannel K ε hε₀.le hε₁.le) = cycleGraph K := by
  ext x x'
  match K with
  | 0 => exact x.elim0
  | 1 =>
    have hxx : x = x' := Subsingleton.elim x x'
    subst hxx
    simp
  | m + 2 =>
    rw [confusabilityGraph_adj, cycleGraph_adj]
    simp_rw [← mem_outputSupport_iff,
      mem_outputSupport_typewriterChannel_succ_succ m hε₀ hε₁]
    have h1_val : (1 : Fin (m + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rintro ⟨hne, y, hy1, hy2⟩
      rcases hy1 with rfl | rfl <;> rcases hy2 with h2 | h2
      · exact False.elim (hne h2)
      · exact Or.inl (by rw [h2, add_sub_cancel_left])
      · exact Or.inr (by rw [← h2, add_sub_cancel_left])
      · exact False.elim (hne (add_right_cancel h2))
    · rintro (h | h)
      · have hne : x ≠ x' := by
          rintro rfl
          have h10 : (1 : Fin (m + 2)) = 0 := by rw [← h, sub_self]
          have hv := congrArg Fin.val h10
          rw [h1_val, Fin.val_zero] at hv
          omega
        exact ⟨hne, x, Or.inl rfl, Or.inr (by rw [← h]; abel)⟩
      · have hne : x ≠ x' := by
          rintro rfl
          have h10 : (1 : Fin (m + 2)) = 0 := by rw [← h, sub_self]
          have hv := congrArg Fin.val h10
          rw [h1_val, Fin.val_zero] at hv
          omega
        exact ⟨hne, x', Or.inr (by rw [← h]; abel), Or.inl rfl⟩

end TypewriterChannel

/-! ### 4. $C_5$ Slope Code and Exact Even-Cycle Zero-Error Capacities -/

section CycleSlopeAndEvenCycles

/-- The length-`2` slope encoder $\varphi(i) = (i, 2i \bmod 5)$ on `Fin 5`. -/
def cycleFiveSlopeMap (i : Fin 5) : Fin 2 → Fin 5 :=
  ![i, 2 * i]

/-- Explicit zero-error decoder for `cycleFiveSlopeMap` over the $C_5$ typewriter channel:
if $y_1 - 2 y_0 \in \{0, 1\} \pmod 5$ return $y_0$, else return $y_0 - 1$. -/
def cycleFiveSlopeDecode (y : Fin 2 → Fin 5) : Fin 5 :=
  if y 1 - 2 * y 0 = 0 ∨ y 1 - 2 * y 0 = 1 then y 0 else y 0 - 1

/-- The length-`2` slope code `cycleFiveSlopeMap` and `cycleFiveSlopeDecode` on `Fin 5`. -/
def cycleFiveSlopeCode : BlockCode (Fin 5) (Fin 5) 2 (Fin 5) where
  enc := cycleFiveSlopeMap
  dec := cycleFiveSlopeDecode

/-- `cycleFiveSlopeCode` is a zero-error block code over `typewriterChannel 5 ε` for all
`ε ∈ (0, 1)`. -/
theorem isZeroErrorCode_cycleFiveSlopeCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsZeroErrorCode (typewriterChannel 5 ε hε₀.le hε₁.le) cycleFiveSlopeCode := by
  intro m y hy
  have h0 := (mem_outputSupport_typewriterChannel_succ_succ 3 hε₀ hε₁ _ _).mp (hy 0)
  have h1 := (mem_outputSupport_typewriterChannel_succ_succ 3 hε₀ hε₁ _ _).mp (hy 1)
  simp only [cycleFiveSlopeCode, cycleFiveSlopeMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  let y₀ := y 0
  let y₁ := y 1
  have hy₀ : y₀ = m ∨ y₀ = m + 1 := h0
  have hy₁ : y₁ = 2 * m ∨ y₁ = 2 * m + 1 := h1
  change (if y₁ - 2 * y₀ = 0 ∨ y₁ - 2 * y₀ = 1 then y₀ else y₀ - 1) = m
  fin_cases m <;> rcases hy₀ with h0' | h0' <;> rcases hy₁ with h1' | h1' <;>
    rw [h0', h1'] <;> decide

/-- Exact Shannon zero-error capacity of $C_5$: $C_0(C_5) = \frac{1}{2} \log_2 5$. -/
theorem zeroErrorCapacity_cycleGraph_five :
    zeroErrorCapacity (cycleGraph 5) = (1 / 2 : ℝ) * Real.logb 2 5 := by
  rw [zeroErrorCapacity_def, shannonCapacity_cycleGraph_five, Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]

/-- Minimal zero-error blocklength for `5` messages on $C_5$ equals `2`. -/
theorem minBlocklength_cycleGraph_five : minBlocklength (cycleGraph 5) 5 = 2 := by
  rw [minBlocklength_def]
  have h2_mem : (2 : ℕ) ∈ {n : ℕ | 5 ≤ ((cycleGraph 5).strongPow n).indepNum} := by
    simp [indepNum_strongPow_two_cycleGraph_five]
  refine le_antisymm (Nat.sInf_le h2_mem) (le_csInf ⟨2, h2_mem⟩ fun n hn ↦ ?_)
  change 5 ≤ ((cycleGraph 5).strongPow n).indepNum at hn
  by_contra hlt
  have hn_le : n ≤ 1 := by omega
  interval_cases n
  · rw [indepNum_strongPow_zero] at hn; omega
  · rw [indepNum_eq_of_iso (Iso.strongPowOne (cycleGraph 5)), indepNum_cycleGraph_five] at hn
    omega

/-- Exact independence number of strong powers of even cycles: for `1 ≤ m` and `1 ≤ n`,
$\alpha(C_{2m}^{\boxtimes n}) = m^n$. -/
theorem indepNum_strongPow_cycleGraph_two_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((cycleGraph (2 * m)).strongPow n).indepNum = m ^ n := by
  have hm2 : 2 ≤ 2 * m := by omega
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 2 := ⟨2 * m - 2, by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := ((cycleGraph (2 * m)).strongPow n).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    let proj : (Fin n → Fin (2 * m)) → (Fin n → Fin m) :=
      fun u i ↦ ⟨(u i).val / 2, Nat.div_lt_of_lt_mul (u i).isLt⟩
    have hinj : Set.InjOn proj (S : Set (Fin n → Fin (2 * m))) := by
      intro u hu v hv hproj
      by_contra huv
      have hadj : ((cycleGraph (2 * m)).strongPow n).Adj u v := by
        refine strongPow_adj.mpr ⟨huv, fun i ↦ ?_⟩
        have hi : (u i).val / 2 = (v i).val / 2 := Fin.ext_iff.mp (congrFun hproj i)
        by_cases heq : u i = v i
        · exact Or.inl heq
        · refine Or.inr ?_
          have hval_ne : (u i).val ≠ (v i).val := fun h ↦ heq (Fin.ext h)
          have hdiff : ((u i).val + 1 = (v i).val) ∨ ((v i).val + 1 = (u i).val) := by omega
          rw [cycleGraph_adj']
          rcases hdiff with h1 | h2
          · right
            have hlt : (u i).val < (v i).val := by omega
            have hsub : (v i - u i).val = (v i).val - (u i).val := by
              rw [Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hlt.le)]
            omega
          · left
            have hlt : (v i).val < (u i).val := by omega
            have hsub : (u i - v i).val = (u i).val - (v i).val := by
              rw [Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hlt.le)]
            omega
      exact hS.isIndepSet hu hv huv hadj
    have hcard_le : S.card ≤ (Finset.univ : Finset (Fin n → Fin m)).card :=
      Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard_le
  · let evenVerts : Finset (Fin (2 * m)) :=
      Finset.univ.image fun j : Fin m ↦ ⟨2 * j.val, by omega⟩
    have heven_inj : Function.Injective (fun j : Fin m ↦ (⟨2 * j.val, by omega⟩ : Fin (2 * m))) :=
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have heven_card : evenVerts.card = m := by
      rw [Finset.card_image_of_injective _ heven_inj, Finset.card_univ, Fintype.card_fin]
    have heven_ind : (cycleGraph (2 * m)).IsIndepSet (evenVerts : Set (Fin (2 * m))) := by
      intro u hu v hv hab hadj
      rw [Finset.mem_coe, Finset.mem_image] at hu hv
      rcases hu with ⟨a, -, rfl⟩
      rcases hv with ⟨b, -, rfl⟩
      rw [cycleGraph_adj'] at hadj
      have hmod_eq : ∀ x y : Fin m,
          ((⟨2 * x.val, by omega⟩ : Fin (2 * m)) - ⟨2 * y.val, by omega⟩).val = 1 → False := by
        intro x y hxy
        rw [Fin.val_sub] at hxy
        dsimp only at hxy
        have hmod := congrArg (· % 2) hxy
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)] at hmod
        omega
      rcases hadj with h1 | h2
      · exact hmod_eq a b h1
      · exact hmod_eq b a h2
    have hm_le : m ≤ (cycleGraph (2 * m)).indepNum := by
      have h_le : evenVerts.card ≤ (cycleGraph (2 * m)).indepNum := heven_ind.card_le_indepNum
      omega
    exact (Nat.pow_le_pow_left hm_le n).trans ((cycleGraph (2 * m)).indepNum_pow_le_strongPow hn)

/-- Exact Shannon capacity of even cycles: for `1 ≤ m`,
`(cycleGraph (2 * m)).shannonCapacity = m`. -/
theorem shannonCapacity_cycleGraph_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (cycleGraph (2 * m)).shannonCapacity = m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    dsimp only
    rw [indepNum_strongPow_cycleGraph_two_mul hm hk, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hm_pos.le]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
    simp [hk_ne]
  · have h1 := (cycleGraph (2 * m)).indepNum_le_shannonCapacity
    have hind1 : (cycleGraph (2 * m)).indepNum = m := by
      simpa [indepNum_eq_of_iso (Iso.strongPowOne (cycleGraph (2 * m)))] using
        indepNum_strongPow_cycleGraph_two_mul hm (n := 1) le_rfl
    simpa [hind1] using h1

/-- Exact Shannon zero-error capacity of even cycles: for `1 ≤ m`,
$C_0(C_{2m}) = \log_2 m$. -/
theorem zeroErrorCapacity_cycleGraph_two_mul {m : ℕ} (hm : 1 ≤ m) :
    zeroErrorCapacity (cycleGraph (2 * m)) = Real.logb 2 m := by
  rw [zeroErrorCapacity_def, shannonCapacity_cycleGraph_two_mul hm]

/-- Independence number of $C_6$: $\alpha(C_6) = 3$. -/
theorem indepNum_cycleGraph_six : (cycleGraph 6).indepNum = 3 := by
  simpa [indepNum_eq_of_iso (Iso.strongPowOne (cycleGraph 6))] using
    indepNum_strongPow_cycleGraph_two_mul (m := 3) (n := 1) (by omega) le_rfl

/-- Minimal zero-error blocklength for `6` messages on $C_6$ equals `2`. -/
theorem minBlocklength_cycleGraph_six : minBlocklength (cycleGraph 6) 6 = 2 := by
  rw [minBlocklength_def]
  have h2_mem : (2 : ℕ) ∈ {n : ℕ | 6 ≤ ((cycleGraph 6).strongPow n).indepNum} := by
    simp [indepNum_strongPow_cycleGraph_two_mul (m := 3) (n := 2) (by omega) (by omega)]
  refine le_antisymm (Nat.sInf_le h2_mem) (le_csInf ⟨2, h2_mem⟩ fun n hn ↦ ?_)
  change 6 ≤ ((cycleGraph 6).strongPow n).indepNum at hn
  by_contra hlt
  have hn_le : n ≤ 1 := by omega
  interval_cases n
  · rw [indepNum_strongPow_zero] at hn; omega
  · rw [indepNum_eq_of_iso (Iso.strongPowOne (cycleGraph 6)), indepNum_cycleGraph_six] at hn
    omega

end CycleSlopeAndEvenCycles

/-! ### 5. Independent-Set Decoding, $C_6$ Parity Schedule, and Packet Digitization -/

section IndependentSetsAndDigitization

/-- Zero-error single-use decoding from an independent set `S` of `confusabilityGraph W`:
when the input is restricted to `S`, any channel output `y` uniquely identifies `x ∈ S`. -/
theorem exists_indSet_decoder {X Y : Type*} [Nonempty X] (W : DiscreteChannel X Y)
    {S : Set X} (hind : (confusabilityGraph W).IsIndepSet S) :
    ∃ dec : Y → X, ∀ x ∈ S, ∀ y ∈ outputSupport W x, dec y = x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun y ↦ if h : ∃ x ∈ S, y ∈ outputSupport W x then h.choose else x₀, fun x hx y hy ↦ ?_⟩
  have hex : ∃ x' ∈ S, y ∈ outputSupport W x' := ⟨x, hx, hy⟩
  dsimp only
  rw [dite_eq_left hex]
  by_contra hne
  exact hind hex.choose_spec.1 hx hne
    (confusabilityGraph_adj.mpr ⟨hne, y, hex.choose_spec.2, hy⟩)

/-- Even-parity independent set $\mathcal{S}_{\mathrm{even}} = \{0, 2, 4\}$ on $C_6$. -/
def evenParitySet : Finset (Fin 6) := {0, 2, 4}

/-- Odd-parity independent set $\mathcal{S}_{\mathrm{odd}} = \{1, 3, 5\}$ on $C_6$. -/
def oddParitySet : Finset (Fin 6) := {1, 3, 5}

/-- `evenParitySet` has cardinality `3`. -/
@[simp] theorem card_evenParitySet : evenParitySet.card = 3 := by decide

/-- `oddParitySet` has cardinality `3`. -/
@[simp] theorem card_oddParitySet : oddParitySet.card = 3 := by decide

/-- `evenParitySet` and `oddParitySet` partition `Fin 6`. -/
theorem evenParitySet_union_oddParitySet :
    evenParitySet ∪ oddParitySet = (Finset.univ : Finset (Fin 6)) := by decide

/-- `evenParitySet` and `oddParitySet` are disjoint. -/
theorem disjoint_evenParitySet_oddParitySet : Disjoint evenParitySet oddParitySet := by decide

/-- `evenParitySet` is an independent set in `cycleGraph 6`. -/
theorem isIndepSet_evenParitySet :
    (cycleGraph 6).IsIndepSet (evenParitySet : Set (Fin 6)) := by
  intro u hu v hv huv hadj
  fin_cases u <;> fin_cases v <;> revert hu hv huv hadj <;> decide

/-- `oddParitySet` is an independent set in `cycleGraph 6`. -/
theorem isIndepSet_oddParitySet :
    (cycleGraph 6).IsIndepSet (oddParitySet : Set (Fin 6)) := by
  intro u hu v hv huv hadj
  fin_cases u <;> fin_cases v <;> revert hu hv huv hadj <;> decide

/-- Explicit single-use decoder $\hat{x}(y \mid \mathcal{S})$ on $C_6$: returns `y` if `y ∈ S`
and `y - 1` otherwise. -/
def parityDecode (S : Finset (Fin 6)) (y : Fin 6) : Fin 6 :=
  if y ∈ S then y else y - 1

/-- Zero-error single-use decoding of `parityDecode` on $C_6$ for both `evenParitySet` and
`oddParitySet`. -/
theorem parityDecode_eq_of_mem_outputSupport {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {S : Finset (Fin 6)} (hS : S = evenParitySet ∨ S = oddParitySet)
    {x y : Fin 6} (hx : x ∈ S)
    (hy : y ∈ outputSupport (typewriterChannel 6 ε hε₀.le hε₁.le) x) :
    parityDecode S y = x := by
  have hy_cases := (mem_outputSupport_typewriterChannel_succ_succ 4 hε₀ hε₁ x y).mp hy
  rcases hS with rfl | rfl <;>
    fin_cases x <;> rcases hy_cases with rfl | rfl <;>
    revert hx <;> decide

/-- Three overlapping independent sets $\{1, 3\}$, $\{2, 4\}$, $\{0, 2\}$ on $C_5$. -/
def cycleFiveOverlappingSets : Fin 3 → Finset (Fin 5) :=
  ![{1, 3}, {2, 4}, {0, 2}]

/-- Each of the three overlapping sets on $C_5$ is an independent set in `cycleGraph 5`. -/
theorem isIndepSet_cycleFiveOverlappingSets (i : Fin 3) :
    (cycleGraph 5).IsIndepSet (cycleFiveOverlappingSets i : Set (Fin 5)) := by
  fin_cases i <;> intro u hu v hv huv hadj <;>
    fin_cases u <;> fin_cases v <;> revert hu hv huv hadj <;> decide

/-- Arm `2` belongs to `2` of the `3` overlapping independent sets on $C_5$. -/
theorem card_filter_two_mem_cycleFiveOverlappingSets :
    (Finset.univ.filter fun i : Fin 3 ↦ (2 : Fin 5) ∈ cycleFiveOverlappingSets i).card = 2 := by
  decide

private lemma baseDigits_sum_eq {q d : ℕ} (hq : 2 ≤ q) {m : ℕ} (hm : m < q ^ d) :
    ∑ j : Fin d, ((m / q ^ j.val) % q) * q ^ j.val = m := by
  have hrec : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((m / q ^ j) % q) * q ^ j = m % q ^ k := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hq_pow : 0 < q ^ k := pow_pos (by omega) k
      have hr_lt : m % q ^ k < q ^ k := Nat.mod_lt m hq_pow
      have ha_mod_lt : (m / q ^ k) % q < q := Nat.mod_lt _ (by omega)
      have hm_eq : m = q ^ k * (m / q ^ k) + m % q ^ k := (Nat.div_add_mod m (q ^ k)).symm
      have ha_eq : m / q ^ k = q * (m / q ^ k / q) + (m / q ^ k) % q :=
        (Nat.div_add_mod (m / q ^ k) q).symm
      have hm_decomp : m = (q ^ k * ((m / q ^ k) % q) + m % q ^ k) +
          (q ^ k * q) * (m / q ^ k / q) := by
        calc
          m = q ^ k * (m / q ^ k) + m % q ^ k := hm_eq
          _ = q ^ k * (q * (m / q ^ k / q) + (m / q ^ k) % q) + m % q ^ k := by
              conv_lhs => rw [ha_eq]
          _ = (q ^ k * ((m / q ^ k) % q) + m % q ^ k) + (q ^ k * q) * (m / q ^ k / q) := by
              ring
      have hrem_lt : q ^ k * ((m / q ^ k) % q) + m % q ^ k < q ^ k * q := by nlinarith
      calc
        m % q ^ k + ((m / q ^ k) % q) * q ^ k = q ^ k * ((m / q ^ k) % q) + m % q ^ k := by
          ring
        _ = (q ^ k * ((m / q ^ k) % q) + m % q ^ k) % (q ^ k * q) :=
          (Nat.mod_eq_of_lt hrem_lt).symm
        _ = ((q ^ k * ((m / q ^ k) % q) + m % q ^ k) + (q ^ k * q) * (m / q ^ k / q)) %
              (q ^ k * q) := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = m % (q ^ k * q) := by rw [← hm_decomp]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((m / q ^ i) % q) * q ^ i), hrec d,
    Nat.mod_eq_of_lt hm]

/-- Concatenating `d` copies of a length-`n₀` `q`-ary digit block code yields a block code of
blocklength `n₀ * d` for `q ^ d` messages. -/
def repeatBlockCode {X Y : Type*} {n₀ q : ℕ}
    (digit : BlockCode X Y n₀ (Fin q)) (d : ℕ) :
    BlockCode X Y (n₀ * d) (Fin d → Fin q) where
  enc digits k := digit.enc (digits (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1
  dec y j := digit.dec fun i ↦ y (finProdFinEquiv (i, j))

/-- Concatenation preserves the zero-error property. -/
theorem isZeroErrorCode_repeatBlockCode {X Y : Type*} {W : DiscreteChannel X Y} {n₀ q : ℕ}
    {digit : BlockCode X Y n₀ (Fin q)} (hdigit : IsZeroErrorCode W digit) (d : ℕ) :
    IsZeroErrorCode W (repeatBlockCode digit d) := by
  intro digits y hy
  funext j
  refine hdigit (digits j) (fun i ↦ y (finProdFinEquiv (i, j))) fun i ↦ ?_
  have hk := hy (finProdFinEquiv (i, j))
  dsimp only [repeatBlockCode] at hk
  rwa [finProdFinEquiv.symm_apply_apply] at hk

/-- Base-`q` packet digitization from a `q`-ary digit code (`2 ≤ q`): conveys any finite message
type `Fin M` (`1 ≤ M`) in `n₀ * Nat.clog q M` channel uses. -/
def digitizeBlockCode {X Y : Type*} {n₀ q M : ℕ}
    (hq : 2 ≤ q) (hM : 1 ≤ M) (digit : BlockCode X Y n₀ (Fin q)) :
    BlockCode X Y (n₀ * Nat.clog q M) (Fin M) :=
  let d := Nat.clog q M
  let base := repeatBlockCode digit d
  let toDigits : Fin M → (Fin d → Fin q) :=
    fun m j ↦ ⟨(m.val / q ^ j.val) % q, Nat.mod_lt _ (by omega)⟩
  let ofDigits : (Fin d → Fin q) → Fin M := fun digits ↦
    let val := ∑ j : Fin d, (digits j).val * q ^ j.val
    if h : val < M then ⟨val, h⟩ else ⟨0, hM⟩
  { enc := fun m ↦ base.enc (toDigits m)
    dec := fun y ↦ ofDigits (base.dec y) }

/-- Base-`q` packet digitization preserves the zero-error property. -/
theorem isZeroErrorCode_digitizeBlockCode {X Y : Type*} {W : DiscreteChannel X Y} {n₀ q M : ℕ}
    (hq : 2 ≤ q) (hM : 1 ≤ M) {digit : BlockCode X Y n₀ (Fin q)}
    (hdigit : IsZeroErrorCode W digit) :
    IsZeroErrorCode W (digitizeBlockCode hq hM digit) := by
  intro m y hy
  have hy' : ∀ i : Fin (n₀ * Nat.clog q M),
      y i ∈ outputSupport W ((repeatBlockCode digit (Nat.clog q M)).enc
        (fun j : Fin (Nat.clog q M) ↦ ⟨(m.val / q ^ j.val) % q, Nat.mod_lt _ (by omega)⟩) i) := hy
  dsimp only [digitizeBlockCode]
  rw [isZeroErrorCode_repeatBlockCode hdigit (Nat.clog q M) _ y hy']
  have hpow : M ≤ q ^ Nat.clog q M := Nat.le_pow_clog (by omega) M
  have hsum : ∑ j : Fin (Nat.clog q M), ((m.val / q ^ j.val) % q) * q ^ j.val = m.val :=
    baseDigits_sum_eq hq (m.isLt.trans_le hpow)
  have hval_lt : (∑ j : Fin (Nat.clog q M), ((m.val / q ^ j.val) % q) * q ^ j.val) < M := by
    rw [hsum]; exact m.isLt
  rw [dite_eq_left hval_lt]
  exact Fin.ext hsum

/-- Periodic independent-set schedule code over `L` consecutive slots starting at offset `t₀`:
when slot `t₀ + j` uses an independent set `S (t₀ + j)` of size at least `q` (`1 ≤ q`),
`L` slots convey `q ^ L` messages. -/
noncomputable def scheduleWindowCode {X Y : Type*} [Nonempty X] (W : DiscreteChannel X Y)
    (S : ℕ → Finset X) (hind : ∀ t : ℕ, (confusabilityGraph W).IsIndepSet (S t : Set X))
    {q : ℕ} (hq : 1 ≤ q) (hcard : ∀ t : ℕ, q ≤ (S t).card) (t₀ L : ℕ) :
    BlockCode X Y L (Fin L → Fin q) := by
  classical
  let slotEnc : ∀ j : Fin L, Fin q → X := fun j d ↦
    ((S (t₀ + j.val)).equivFinOfCardEq (rfl : (S (t₀ + j.val)).card = (S (t₀ + j.val)).card)
      |>.symm ⟨d.val, d.isLt.trans_le (hcard (t₀ + j.val))⟩).1
  let slotDec : ∀ j : Fin L, Y → X := fun j ↦ (exists_indSet_decoder W (hind (t₀ + j.val))).choose
  let slotInv : ∀ j : Fin L, X → Fin q := fun j x ↦
    if hx : x ∈ S (t₀ + j.val) then
      let idx := (S (t₀ + j.val)).equivFinOfCardEq rfl ⟨x, hx⟩
      if hlt : idx.val < q then ⟨idx.val, hlt⟩ else ⟨0, hq⟩
    else ⟨0, hq⟩
  exact
    { enc := fun digits j ↦ slotEnc j (digits j)
      dec := fun y j ↦ slotInv j (slotDec j (y j)) }

/-- The periodic independent-set schedule code `scheduleWindowCode` is zero-error over `W`. -/
theorem isZeroErrorCode_scheduleWindowCode {X Y : Type*} [Nonempty X] (W : DiscreteChannel X Y)
    (S : ℕ → Finset X) (hind : ∀ t : ℕ, (confusabilityGraph W).IsIndepSet (S t : Set X))
    {q : ℕ} (hq : 1 ≤ q) (hcard : ∀ t : ℕ, q ≤ (S t).card) (t₀ L : ℕ) :
    IsZeroErrorCode W (scheduleWindowCode W S hind hq hcard t₀ L) := by
  classical
  intro digits y hy
  funext j
  dsimp only [scheduleWindowCode]
  let slotEnc : ∀ j : Fin L, Fin q → X := fun j d ↦
    ((S (t₀ + j.val)).equivFinOfCardEq (rfl : (S (t₀ + j.val)).card = (S (t₀ + j.val)).card)
      |>.symm ⟨d.val, d.isLt.trans_le (hcard (t₀ + j.val))⟩).1
  let slotDec : ∀ j : Fin L, Y → X := fun j ↦ (exists_indSet_decoder W (hind (t₀ + j.val))).choose
  have hmem : slotEnc j (digits j) ∈ S (t₀ + j.val) :=
    ((S (t₀ + j.val)).equivFinOfCardEq rfl
      |>.symm ⟨(digits j).val, (digits j).isLt.trans_le (hcard (t₀ + j.val))⟩).2
  have hdec : slotDec j (y j) = slotEnc j (digits j) :=
    (exists_indSet_decoder W (hind (t₀ + j.val))).choose_spec _ hmem (y j) (hy j)
  change (if hx : slotDec j (y j) ∈ S (t₀ + j.val) then
      let idx := (S (t₀ + j.val)).equivFinOfCardEq rfl ⟨slotDec j (y j), hx⟩
      if hlt : idx.val < q then ⟨idx.val, hlt⟩ else ⟨0, hq⟩
    else ⟨0, hq⟩) = digits j
  rw [hdec, dite_eq_left hmem]
  have hidx_eq : ((S (t₀ + j.val)).equivFinOfCardEq rfl) ⟨slotEnc j (digits j), hmem⟩ =
      ⟨(digits j).val, (digits j).isLt.trans_le (hcard (t₀ + j.val))⟩ := by
    dsimp only [slotEnc]
    exact ((S (t₀ + j.val)).equivFinOfCardEq rfl).apply_symm_apply _
  have hlt : (((S (t₀ + j.val)).equivFinOfCardEq rfl) ⟨slotEnc j (digits j), hmem⟩).val < q := by
    rw [hidx_eq]; exact (digits j).isLt
  rw [dite_eq_left hlt]
  refine Fin.ext ?_
  change ((S (t₀ + j.val)).equivFinOfCardEq rfl ⟨slotEnc j (digits j), hmem⟩).val = (digits j).val
  rw [hidx_eq]

/-- Base-`q` packet digitization over a periodic independent-set schedule starting at `t₀`:
conveys any finite message type `Fin M` (`1 ≤ M`) in `Nat.clog q M` slots. -/
noncomputable def digitizeScheduleCode {X Y : Type*} [Nonempty X] (W : DiscreteChannel X Y)
    (S : ℕ → Finset X) (hind : ∀ t : ℕ, (confusabilityGraph W).IsIndepSet (S t : Set X))
    {q M : ℕ} (hq : 2 ≤ q) (hM : 1 ≤ M) (hcard : ∀ t : ℕ, q ≤ (S t).card) (t₀ : ℕ) :
    BlockCode X Y (Nat.clog q M) (Fin M) :=
  let d := Nat.clog q M
  let base := scheduleWindowCode W S hind (by omega) hcard t₀ d
  let toDigits : Fin M → (Fin d → Fin q) :=
    fun m j ↦ ⟨(m.val / q ^ j.val) % q, Nat.mod_lt _ (by omega)⟩
  let ofDigits : (Fin d → Fin q) → Fin M := fun digits ↦
    let val := ∑ j : Fin d, (digits j).val * q ^ j.val
    if h : val < M then ⟨val, h⟩ else ⟨0, hM⟩
  { enc := fun m ↦ base.enc (toDigits m)
    dec := fun y ↦ ofDigits (base.dec y) }

/-- Base-`q` schedule packet digitization is zero-error over `W`. -/
theorem isZeroErrorCode_digitizeScheduleCode {X Y : Type*} [Nonempty X] (W : DiscreteChannel X Y)
    (S : ℕ → Finset X) (hind : ∀ t : ℕ, (confusabilityGraph W).IsIndepSet (S t : Set X))
    {q M : ℕ} (hq : 2 ≤ q) (hM : 1 ≤ M) (hcard : ∀ t : ℕ, q ≤ (S t).card) (t₀ : ℕ) :
    IsZeroErrorCode W (digitizeScheduleCode W S hind hq hM hcard t₀) := by
  intro m y hy
  dsimp only [digitizeScheduleCode]
  rw [isZeroErrorCode_scheduleWindowCode W S hind (by omega) hcard t₀ (Nat.clog q M) _ y hy]
  have hpow : M ≤ q ^ Nat.clog q M := Nat.le_pow_clog (by omega) M
  have hsum : ∑ j : Fin (Nat.clog q M), ((m.val / q ^ j.val) % q) * q ^ j.val = m.val :=
    baseDigits_sum_eq hq (m.isLt.trans_le hpow)
  have hval_lt : (∑ j : Fin (Nat.clog q M), ((m.val / q ^ j.val) % q) * q ^ j.val) < M := by
    rw [hsum]; exact m.isLt
  rw [dite_eq_left hval_lt]
  exact Fin.ext hsum

/-- Explicit length-`6` plan packet code on $C_5$ (`2 * Nat.clog 5 (2 ^ 5 - 1) = 6`)
for any plan family indexed by `Fin M` with `1 ≤ M` and `M ≤ 2 ^ 5 - 1`. -/
def cycleFivePlanPacketCode {M : ℕ} (hM₁ : 1 ≤ M) (hM₂ : M ≤ 2 ^ 5 - 1) :
    BlockCode (Fin 5) (Fin 5) 6 (Fin M) :=
  let c := digitizeBlockCode (by omega : 2 ≤ 5) hM₁ cycleFiveSlopeCode
  have hlen : 2 * Nat.clog 5 M ≤ 6 := by
    have hclog : Nat.clog 5 M ≤ 3 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 5)).mpr (by omega)
    omega
  { enc := fun m j ↦ if hj : j.val < 2 * Nat.clog 5 M then c.enc m ⟨j.val, hj⟩ else 0
    dec := fun y ↦ c.dec fun j ↦ y ⟨j.val, j.isLt.trans_le hlen⟩ }

/-- `cycleFivePlanPacketCode` is zero-error over `typewriterChannel 5 ε` for all `ε ∈ (0, 1)`. -/
theorem isZeroErrorCode_cycleFivePlanPacketCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {M : ℕ} (hM₁ : 1 ≤ M) (hM₂ : M ≤ 2 ^ 5 - 1) :
    IsZeroErrorCode (typewriterChannel 5 ε hε₀.le hε₁.le) (cycleFivePlanPacketCode hM₁ hM₂) := by
  intro m y hy
  have hlen : 2 * Nat.clog 5 M ≤ 6 := by
    have hclog : Nat.clog 5 M ≤ 3 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 5)).mpr (by omega)
    omega
  dsimp only [cycleFivePlanPacketCode]
  refine isZeroErrorCode_digitizeBlockCode (by omega : 2 ≤ 5) hM₁
    (isZeroErrorCode_cycleFiveSlopeCode hε₀ hε₁) m _ fun j ↦ ?_
  have hj := hy ⟨j.val, j.isLt.trans_le hlen⟩
  dsimp only [cycleFivePlanPacketCode] at hj
  rwa [dite_eq_left j.isLt] at hj

/-- Alternating $C_6$ parity schedule activating `evenParitySet` on even indices and `oddParitySet`
on odd indices. -/
def alternatingParitySet (t : ℕ) : Finset (Fin 6) :=
  if Even t then evenParitySet else oddParitySet

/-- Every slot of `alternatingParitySet` is an independent set in `confusabilityGraph` of
`typewriterChannel 6 ε`. -/
theorem isIndepSet_alternatingParitySet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (t : ℕ) :
    (confusabilityGraph (typewriterChannel 6 ε hε₀.le hε₁.le)).IsIndepSet
      (alternatingParitySet t : Set (Fin 6)) := by
  rw [confusabilityGraph_typewriterChannel 6 hε₀ hε₁]
  unfold alternatingParitySet
  split_ifs
  · exact isIndepSet_evenParitySet
  · exact isIndepSet_oddParitySet

/-- Every slot of `alternatingParitySet` has cardinality `3`. -/
@[simp] theorem card_alternatingParitySet (t : ℕ) : (alternatingParitySet t).card = 3 := by
  unfold alternatingParitySet
  split_ifs <;> simp

/-- Explicit length-`4` plan packet code on $C_6$ (`Nat.clog 3 (2 ^ 6 - 1) = 4`)
starting at any clock offset `t₀ : ℕ`, for any plan family `Fin M` with `1 ≤ M ≤ 2 ^ 6 - 1`. -/
noncomputable def cycleSixPlanPacketCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (t₀ : ℕ) {M : ℕ} (hM₁ : 1 ≤ M) (hM₂ : M ≤ 2 ^ 6 - 1) :
    BlockCode (Fin 6) (Fin 6) 4 (Fin M) :=
  let c := digitizeScheduleCode (typewriterChannel 6 ε hε₀.le hε₁.le) alternatingParitySet
    (isIndepSet_alternatingParitySet hε₀ hε₁) (by omega : 2 ≤ 3) hM₁
    (fun t ↦ by simp) t₀
  have hlen : Nat.clog 3 M ≤ 4 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 3)).mpr (by omega)
  { enc := fun m j ↦ if hj : j.val < Nat.clog 3 M then c.enc m ⟨j.val, hj⟩ else
      if Even (t₀ + j.val) then 0 else 1
    dec := fun y ↦ c.dec fun j ↦ y ⟨j.val, j.isLt.trans_le hlen⟩ }

/-- `cycleSixPlanPacketCode` is zero-error over `typewriterChannel 6 ε` for all `ε ∈ (0, 1)`. -/
theorem isZeroErrorCode_cycleSixPlanPacketCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (t₀ : ℕ) {M : ℕ} (hM₁ : 1 ≤ M) (hM₂ : M ≤ 2 ^ 6 - 1) :
    IsZeroErrorCode (typewriterChannel 6 ε hε₀.le hε₁.le)
      (cycleSixPlanPacketCode hε₀ hε₁ t₀ hM₁ hM₂) := by
  intro m y hy
  have hlen : Nat.clog 3 M ≤ 4 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 3)).mpr (by omega)
  dsimp only [cycleSixPlanPacketCode]
  refine isZeroErrorCode_digitizeScheduleCode (typewriterChannel 6 ε hε₀.le hε₁.le)
    alternatingParitySet (isIndepSet_alternatingParitySet hε₀ hε₁) (by omega : 2 ≤ 3) hM₁
    (fun t ↦ by simp) t₀ m _ fun j ↦ ?_
  have hj := hy ⟨j.val, j.isLt.trans_le hlen⟩
  dsimp only [cycleSixPlanPacketCode] at hj
  rwa [dite_eq_left j.isLt] at hj

end IndependentSetsAndDigitization

end Papers.arxiv_2604_02255
