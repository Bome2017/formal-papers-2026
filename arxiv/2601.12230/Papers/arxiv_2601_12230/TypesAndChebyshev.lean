module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2601_12230.SoftCovering

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Empirical Types, Holevo Information, Product Chebyshev Inequality, and Entropy-Variance Bounds

This module establishes the finite-alphabet type machinery, channel entropy measures, and
probability/concentration inequalities needed for Section V of `arXiv:2601.12230v1`:

1. **Empirical types and type classes**:
   `seqType` ($T_{x^n}$), `IsNType`, `typeClass` ($\mathcal{X}_T^n$), `NType` ($\mathcal{T}_n$),
   polynomial type counting `card_nType_le` ($|\mathcal{T}_n| \le (n+1)^{|\mathcal{X}|}$), and
   `sum_typeClass_eq_n_mul` ($\sum_k f(x_k) = n \sum_x T(x) f(x)$ for $x^n \in \mathcal{X}_T^n$).
2. **Product channel states and Holevo quantities**:
   `tensorState` ($\rho^{\otimes n}$), `channelTensorState` ($W_{x^n} := \bigotimes_k W_{x_k}$ via
   `Matrix.piKronecker`), `typeChannelOutput` ($W_T$), `condVonNeumannEntropy` ($H(W|T)$),
   `holevoInfo` ($I(T, W)$), `holevoCapacity` ($C(W)$), and `iidDist` ($p^n$).
3. **Finite-product Chebyshev inequality and information-variance bounds**:
   `sum_piProd_mul_sum`, `sum_piProd_mul_sum_sq_eq_sum_var`, `sum_piProd_filter_ge_le`,
   `mul_log_sq_le_four_div_exp_sq`, `sum_mul_log_sq_le_card_cube_div_exp_sq`, and
   `sum_mul_negLog_sub_entropy_sq_le` ($\sum_i p_i (-\ln p_i - H(p))^2 \le |\iota|^3 / e^2$).

## Main declarations

- `Papers.arxiv_2601_12230.seqType`, `Papers.arxiv_2601_12230.IsNType`,
  `Papers.arxiv_2601_12230.typeClass`, `Papers.arxiv_2601_12230.NType`,
  `Papers.arxiv_2601_12230.card_nType_le`, `Papers.arxiv_2601_12230.sum_typeClass_eq_n_mul`
- `Papers.arxiv_2601_12230.tensorState`, `Papers.arxiv_2601_12230.channelTensorState`,
  `Papers.arxiv_2601_12230.typeChannelOutput`,
  `Papers.arxiv_2601_12230.condVonNeumannEntropy`, `Papers.arxiv_2601_12230.holevoInfo`,
  `Papers.arxiv_2601_12230.holevoCapacity`, `Papers.arxiv_2601_12230.iidDist`
- `Papers.arxiv_2601_12230.sum_piProd_filter_ge_le`,
  `Papers.arxiv_2601_12230.sum_mul_log_sq_le_card_cube_div_exp_sq`,
  `Papers.arxiv_2601_12230.sum_mul_negLog_sub_entropy_sq_le`

## Source correspondence

- Section V: empirical types $\mathcal{X}_T^n$, product states $W_{x^n}$, average output $W_T$,
  conditional entropy $H(W|T)$, Holevo information $I(T, W)$, and Holevo capacity $C(W)$.
- Winter's typicality variance / Chebyshev framework and i.i.d. type concentration.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix ProbabilityTheory Set
open scoped ComplexOrder

namespace Papers.arxiv_2601_12230

/-! ### 1. Empirical Types, Type Classes, Product Channel States, and Holevo Quantities -/

section TypesAndHolevo

variable {X d : Type*}

section TypeDefs

variable [DecidableEq X]

/-- The empirical type $T_{x^n}(x) := \frac{1}{n} |\{k : x_k = x\}|$ of a sequence
`xSeq : Fin n → X`. -/
def seqType {n : ℕ} (xSeq : Fin n → X) (x : X) : ℝ :=
  ((Finset.univ.filter fun k : Fin n ↦ xSeq k = x).card : ℝ) / (n : ℝ)

theorem seqType_def {n : ℕ} (xSeq : Fin n → X) (x : X) :
    seqType xSeq x =
      ((Finset.univ.filter fun k : Fin n ↦ xSeq k = x).card : ℝ) / (n : ℝ) := by rfl

theorem seqType_nonneg {n : ℕ} (xSeq : Fin n → X) (x : X) : 0 ≤ seqType xSeq x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_seqType_eq_one [Fintype X] {n : ℕ} (hn : 0 < n) (xSeq : Fin n → X) :
    ∑ x : X, seqType xSeq x = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [seqType_def, ← Finset.sum_div, ← Nat.cast_sum]
  have hpart :
      ∑ x : X, (Finset.univ.filter fun k : Fin n ↦ xSeq k = x).card = n := by
    have hdisj : (↑(Finset.univ : Finset X) : Set X).PairwiseDisjoint
        (fun x ↦ Finset.univ.filter fun k : Fin n ↦ xSeq k = x) := by
      intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun k hka hkb ↦ ?_
      exact hab ((Finset.mem_filter.mp hka).2.symm.trans (Finset.mem_filter.mp hkb).2)
    have hunion : Finset.univ.biUnion
        (fun x : X ↦ Finset.univ.filter fun k : Fin n ↦ xSeq k = x) = Finset.univ := by
      ext k; simp
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_fin]
  rw [hpart, div_self hn']

theorem isProbDist_seqType [Fintype X] {n : ℕ} (hn : 0 < n) (xSeq : Fin n → X) :
    IsProbDist (seqType xSeq) :=
  (isProbDist_iff).mpr ⟨seqType_nonneg xSeq, sum_seqType_eq_one hn xSeq⟩

/-- Predicate stating that `T : X → ℝ` is an `n`-type on `X`, i.e., `T = seqType xSeq` for some
sequence `xSeq : Fin n → X`. -/
def IsNType (n : ℕ) (T : X → ℝ) : Prop :=
  ∃ xSeq : Fin n → X, seqType xSeq = T

theorem isNType_def (n : ℕ) (T : X → ℝ) :
    IsNType n T = ∃ xSeq : Fin n → X, seqType xSeq = T := by rfl

theorem isNType_iff {n : ℕ} {T : X → ℝ} :
    IsNType n T ↔ ∃ xSeq : Fin n → X, seqType xSeq = T := by rfl

theorem isNType_seqType {n : ℕ} (xSeq : Fin n → X) : IsNType n (seqType xSeq) :=
  ⟨xSeq, rfl⟩

theorem IsNType.isProbDist [Fintype X] {n : ℕ} (hn : 0 < n) {T : X → ℝ} (hT : IsNType n T) :
    IsProbDist T := by
  rcases hT with ⟨xSeq, rfl⟩
  exact isProbDist_seqType hn xSeq

/-- The type class $\mathcal{X}_T^n := \{x^n \in \mathcal{X}^n : T_{x^n} = T\}$ of all length-`n`
sequences of type `T`. -/
def typeClass (n : ℕ) (T : X → ℝ) : Set (Fin n → X) :=
  {xSeq : Fin n → X | seqType xSeq = T}

theorem typeClass_def (n : ℕ) (T : X → ℝ) :
    typeClass n T = {xSeq : Fin n → X | seqType xSeq = T} := by rfl

@[simp, grind =]
theorem mem_typeClass_iff {n : ℕ} {T : X → ℝ} {xSeq : Fin n → X} :
    xSeq ∈ typeClass n T ↔ seqType xSeq = T := by rfl

theorem IsNType.nonempty_typeClass {n : ℕ} {T : X → ℝ} (hT : IsNType n T) :
    (typeClass n T).Nonempty :=
  hT

theorem typeClass_nonempty_of_isNType {n : ℕ} {T : X → ℝ} (hT : IsNType n T) :
    Nonempty (typeClass n T) :=
  ⟨⟨hT.choose, mem_typeClass_iff.mpr hT.choose_spec⟩⟩

noncomputable instance instFintypeTypeClass [Finite X] (n : ℕ) (T : X → ℝ) :
    Fintype (typeClass n T) :=
  Fintype.ofFinite _

omit [DecidableEq X] in
/-- Finite subtype of `n`-types on `X`. -/
abbrev NType (X : Type*) [DecidableEq X] (n : ℕ) : Type _ :=
  {T : X → ℝ // IsNType n T}

theorem finite_setOf_isNType [Finite X] (n : ℕ) : {T : X → ℝ | IsNType n T}.Finite := by
  have : {T : X → ℝ | IsNType n T} = Set.range (seqType (X := X) (n := n)) := by
    ext T; simp [isNType_iff, eq_comm]
  rw [this]
  exact Set.finite_range _

noncomputable instance instFintypeNType [Finite X] (n : ℕ) : Fintype (NType X n) :=
  (finite_setOf_isNType (X := X) n).fintype

/-- Polynomial upper bound on the number of `n`-types on `X`:
$|\mathcal{T}_n| \le (n + 1)^{|\mathcal{X}|}$. -/
theorem card_nType_le [Fintype X] (n : ℕ) :
    Fintype.card (NType X n) ≤ (n + 1) ^ Fintype.card X := by
  classical
  let f : NType X n → (X → Fin (n + 1)) := fun T x ↦
    ⟨(Finset.univ.filter fun k : Fin n ↦ T.2.choose k = x).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩
  have hf : Function.Injective f := by
    intro T₁ T₂ h12
    apply Subtype.ext
    ext x
    have hc : (Finset.univ.filter fun k : Fin n ↦ T₁.2.choose k = x).card =
        (Finset.univ.filter fun k : Fin n ↦ T₂.2.choose k = x).card :=
      congrArg (fun g : X → Fin (n + 1) ↦ (g x).1) h12
    rw [← T₁.2.choose_spec, ← T₂.2.choose_spec, seqType_def, seqType_def, hc]
  simpa [Fintype.card_pi, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The set of `n`-types on a nonempty alphabet `X` is nonempty. -/
theorem nType_nonempty [Nonempty X] (n : ℕ) : Nonempty (NType X n) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨seqType (fun _ : Fin n ↦ x₀), isNType_seqType _⟩⟩

/-- For any `xSeq ∈ typeClass n T` and any function `f : X → ℝ`,
$\sum_{k=1}^n f(x_k) = n \sum_{x \in \mathcal{X}} T(x) f(x)$. -/
theorem sum_typeClass_eq_n_mul [Fintype X] {n : ℕ} {T : X → ℝ} {xSeq : Fin n → X}
    (hx : xSeq ∈ typeClass n T) (f : X → ℝ) :
    ∑ k : Fin n, f (xSeq k) = (n : ℝ) * ∑ x : X, T x * f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdisj : (↑(Finset.univ : Finset X) : Set X).PairwiseDisjoint
        (fun x ↦ Finset.univ.filter fun k : Fin n ↦ xSeq k = x) := by
      intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun k hka hkb ↦ ?_
      exact hab ((Finset.mem_filter.mp hka).2.symm.trans (Finset.mem_filter.mp hkb).2)
    have hunion : Finset.univ.biUnion
        (fun x : X ↦ Finset.univ.filter fun k : Fin n ↦ xSeq k = x) = Finset.univ := by
      ext k; simp
    calc ∑ k : Fin n, f (xSeq k)
        = ∑ x : X, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ xSeq k = x), f (xSeq k) := by
          conv_lhs => rw [← hunion, Finset.sum_biUnion hdisj]
      _ = ∑ x : X, ((Finset.univ.filter fun k : Fin n ↦ xSeq k = x).card : ℝ) * f x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]]
          simp [nsmul_eq_mul]
      _ = (n : ℝ) * ∑ x : X, T x * f x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mem_typeClass_iff.mp hx, seqType_def]
          field_simp [hn']

/-- Any symbol appearing in `xSeq ∈ typeClass n T` has positive type probability `T (xSeq k)`. -/
theorem type_pos_of_mem_typeClass {n : ℕ} {T : X → ℝ} {xSeq : Fin n → X}
    (hx : xSeq ∈ typeClass n T) (k : Fin n) : 0 < T (xSeq k) := by
  have hn : 0 < n := k.pos
  have hcard : 0 < (Finset.univ.filter fun j : Fin n ↦ xSeq j = xSeq k).card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  rw [← mem_typeClass_iff.mp hx, seqType_def]
  exact div_pos (Nat.cast_pos.mpr hcard) (Nat.cast_pos.mpr hn)

end TypeDefs

section ProductStatesAndHolevo

/-- The `n`-fold tensor-power state $\rho^{\otimes n}$ as a `Matrix (Fin n → d) (Fin n → d) ℂ`
via canonical `Matrix.piKronecker`. -/
def tensorState (ρ : Matrix d d ℂ) (n : ℕ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.piKronecker fun _ : Fin n ↦ ρ

theorem tensorState_def (ρ : Matrix d d ℂ) (n : ℕ) :
    tensorState ρ n = Matrix.piKronecker fun _ : Fin n ↦ ρ := by rfl

theorem isHermitian_tensorState {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (n : ℕ) :
    (tensorState ρ n).IsHermitian :=
  IsHermitian.piKronecker fun _ ↦ hρ

theorem posSemidef_tensorState [Finite d] {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    (tensorState ρ n).PosSemidef :=
  PosSemidef.piKronecker fun _ ↦ hρ

theorem trace_tensorState [Fintype d] (ρ : Matrix d d ℂ) (n : ℕ) :
    (tensorState ρ n).trace = ρ.trace ^ n := by
  classical
  rw [tensorState_def, Matrix.trace_piKronecker]
  simp

theorem isDensityMatrix_tensorState [Fintype d] {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (n : ℕ) : (tensorState ρ n).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨posSemidef_tensorState hρ.posSemidef n, by rw [trace_tensorState, hρ.trace, one_pow]⟩

/-- The `n`-shot memoryless C-Q channel output state
$W_{x^n} := \bigotimes_{k=1}^n W_{x_k}$ on `Fin n → d` for `xSeq : Fin n → X`. -/
def channelTensorState (W : X → Matrix d d ℂ) {n : ℕ} (xSeq : Fin n → X) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.piKronecker fun k : Fin n ↦ W (xSeq k)

theorem channelTensorState_def (W : X → Matrix d d ℂ) {n : ℕ} (xSeq : Fin n → X) :
    channelTensorState W xSeq = Matrix.piKronecker fun k : Fin n ↦ W (xSeq k) := by rfl

theorem isHermitian_channelTensorState {W : X → Matrix d d ℂ} (hW : ∀ x, (W x).IsHermitian)
    {n : ℕ} (xSeq : Fin n → X) : (channelTensorState W xSeq).IsHermitian :=
  IsHermitian.piKronecker fun k ↦ hW (xSeq k)

theorem posSemidef_channelTensorState [Finite d] {W : X → Matrix d d ℂ}
    (hW : ∀ x, (W x).PosSemidef) {n : ℕ} (xSeq : Fin n → X) :
    (channelTensorState W xSeq).PosSemidef :=
  PosSemidef.piKronecker fun k ↦ hW (xSeq k)

theorem trace_channelTensorState [Fintype d] {W : X → Matrix d d ℂ} (hW : ∀ x, (W x).trace = 1)
    {n : ℕ} (xSeq : Fin n → X) : (channelTensorState W xSeq).trace = 1 := by
  classical
  rw [channelTensorState_def, Matrix.trace_piKronecker]
  exact Finset.prod_eq_one fun k _ ↦ hW (xSeq k)

theorem isDensityMatrix_channelTensorState [Fintype d] {W : X → Matrix d d ℂ}
    (hW : IsCQChannel W) {n : ℕ} (xSeq : Fin n → X) :
    (channelTensorState W xSeq).IsDensityMatrix := by
  rw [isCQChannel_iff] at hW
  exact (isDensityMatrix_iff).mpr
    ⟨posSemidef_channelTensorState (fun x ↦ (hW x).posSemidef) xSeq,
      trace_channelTensorState (fun x ↦ (hW x).trace) xSeq⟩

theorem isCQChannel_channelTensorState [Fintype d] {W : X → Matrix d d ℂ}
    (hW : IsCQChannel W) (n : ℕ) : IsCQChannel (channelTensorState W (n := n)) := by
  rw [isCQChannel_iff]
  exact fun xSeq ↦ isDensityMatrix_channelTensorState hW xSeq

/-- The i.i.d. `n`-fold product distribution $p^n(x^n) := \prod_{k=1}^n p(x_k)$. -/
def iidDist (p : X → ℝ) (n : ℕ) (xSeq : Fin n → X) : ℝ :=
  ∏ k : Fin n, p (xSeq k)

theorem iidDist_def (p : X → ℝ) (n : ℕ) (xSeq : Fin n → X) :
    iidDist p n xSeq = ∏ k : Fin n, p (xSeq k) := by rfl

theorem isProbDist_iidDist [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (n : ℕ) :
    IsProbDist (iidDist p n) := by
  rw [isProbDist_iff]
  refine ⟨fun xSeq ↦ Finset.prod_nonneg fun k _ ↦ hp.nonneg (xSeq k), ?_⟩
  simp only [iidDist_def, ← Fintype.prod_sum, hp.sum_eq_one, Finset.prod_const_one]

/-- The average output state $W_T := \sum_{x \in \mathcal{X}} T(x) W_x$ induced by weighting `W`
by `T : X → ℝ` (namely `channelOutput W T`). -/
def typeChannelOutput [Fintype X] (W : X → Matrix d d ℂ) (T : X → ℝ) : Matrix d d ℂ :=
  channelOutput W T

theorem typeChannelOutput_def [Fintype X] (W : X → Matrix d d ℂ) (T : X → ℝ) :
    typeChannelOutput W T = channelOutput W T := by rfl

variable [Fintype X] [Fintype d] [DecidableEq d]

/-- The conditional von Neumann entropy $H(W \mid T) := \sum_{x \in \mathcal{X}} T(x) H(W_x)$ of
a C-Q channel `W` with respect to input weights `T : X → ℝ`. -/
def condVonNeumannEntropy (W : X → Matrix d d ℂ) (T : X → ℝ) : ℝ :=
  ∑ x : X, T x * (W x).vonNeumannEntropy

theorem condVonNeumannEntropy_def (W : X → Matrix d d ℂ) (T : X → ℝ) :
    condVonNeumannEntropy W T = ∑ x : X, T x * (W x).vonNeumannEntropy := by rfl

/-- The Holevo information $I(T, W) := H(W_T) - H(W \mid T)$ of a C-Q channel `W` with respect
to input weights `T : X → ℝ`. -/
def holevoInfo (T : X → ℝ) (W : X → Matrix d d ℂ) : ℝ :=
  (channelOutput W T).vonNeumannEntropy - condVonNeumannEntropy W T

theorem holevoInfo_def (T : X → ℝ) (W : X → Matrix d d ℂ) :
    holevoInfo T W = (channelOutput W T).vonNeumannEntropy - condVonNeumannEntropy W T := by rfl

theorem holevoInfo_nonneg {T : X → ℝ} {W : X → Matrix d d ℂ}
    (hT : IsProbDist T) (hW : IsCQChannel W) : 0 ≤ holevoInfo T W := by
  rw [isCQChannel_iff] at hW
  rw [holevoInfo_def, condVonNeumannEntropy_def, sub_nonneg, channelOutput_def]
  exact Matrix.sum_mul_vonNeumannEntropy_le Finset.univ (fun x _ ↦ hT.nonneg x) hT.sum_eq_one
    fun x _ ↦ (hW x).posSemidef

theorem holevoInfo_le_log_card {T : X → ℝ} {W : X → Matrix d d ℂ}
    (hT : IsProbDist T) (hW : IsCQChannel W) : holevoInfo T W ≤ Real.log (Fintype.card d) := by
  have hW' := (isCQChannel_iff.mp hW)
  rw [holevoInfo_def, condVonNeumannEntropy_def]
  have h1 := (isDensityMatrix_channelOutput hW hT).vonNeumannEntropy_le_log_card
  have h2 : 0 ≤ ∑ x : X, T x * (W x).vonNeumannEntropy :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hT.nonneg x) (hW' x).vonNeumannEntropy_nonneg
  linarith

/-- The Holevo capacity $C(W) := \sup_{p \in \mathcal{P}(\mathcal{X})} I(p, W)$ of a C-Q channel
`W : X → Matrix d d ℂ`. -/
def holevoCapacity (W : X → Matrix d d ℂ) : ℝ :=
  sSup {r : ℝ | ∃ p : X → ℝ, IsProbDist p ∧ holevoInfo p W = r}

theorem holevoCapacity_def (W : X → Matrix d d ℂ) :
    holevoCapacity W = sSup {r : ℝ | ∃ p : X → ℝ, IsProbDist p ∧ holevoInfo p W = r} := by rfl

theorem bddAbove_range_holevoInfo {W : X → Matrix d d ℂ} (hW : IsCQChannel W) :
    BddAbove {r : ℝ | ∃ p : X → ℝ, IsProbDist p ∧ holevoInfo p W = r} :=
  ⟨Real.log (Fintype.card d), fun _ ⟨_, hp, hreq⟩ ↦ hreq ▸ holevoInfo_le_log_card hp hW⟩

theorem holevoInfo_le_holevoCapacity {W : X → Matrix d d ℂ} (hW : IsCQChannel W)
    {p : X → ℝ} (hp : IsProbDist p) : holevoInfo p W ≤ holevoCapacity W :=
  le_csSup (bddAbove_range_holevoInfo hW) ⟨p, hp, rfl⟩

theorem holevoCapacity_nonneg [Nonempty X] {W : X → Matrix d d ℂ}
    (hW : IsCQChannel W) : 0 ≤ holevoCapacity W := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hp := isProbDist_ite_eq x₀
  exact (holevoInfo_nonneg hp hW).trans (holevoInfo_le_holevoCapacity hW hp)

end ProductStatesAndHolevo

end TypesAndHolevo

/-! ### 2. Finite-Sum Product Chebyshev Inequality and Scalar Entropy-Variance Bound -/

section ChebyshevAndEntropyVariance

private lemma finset_product_sum_mul {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, α k → ℝ) (f : ∀ k, α k → ℝ) :
    ∑ σ : ∀ k, α k, (∏ k, w k (σ k)) * (∑ k, f k (σ k)) =
      ∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, ∑ a, w j a) * ∑ a, w k a * f k a := by
  rw [Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum .., Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap :
      (∑ σ : ∀ j, α j, (∏ j, w j (σ j)) * f k (σ k)) =
        ∑ p : (∀ j : {j : Fin n // j ≠ k}, α j) × α k,
          (∏ j : {j : Fin n // j ≠ k}, w j.1 (p.1 j)) * (w k p.2 * f k p.2) := by
    refine Fintype.sum_equiv (Matrix.piSplitRight k α) _ _ fun σ ↦ ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ w j (σ j)) k]
    simp only [Matrix.piSplitRight_apply_fst, Matrix.piSplitRight_apply_snd]
    ring
  rw [hswap, Fintype.sum_prod_type]
  calc ∑ x : ∀ j : {j : Fin n // j ≠ k}, α j,
        ∑ y : α k, (∏ j, w j.1 (x j)) * (w k y * f k y)
      = ∑ x : ∀ j : {j : Fin n // j ≠ k}, α j,
          (∏ j, w j.1 (x j)) * ∑ y : α k, w k y * f k y := by
        refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ x : ∀ j : {j : Fin n // j ≠ k}, α j, ∏ j, w j.1 (x j)) *
          ∑ y : α k, w k y * f k y := (Finset.sum_mul _ _ _).symm
    _ = (∏ j ∈ Finset.univ.erase k, ∑ a, w j a) * ∑ a, w k a * f k a := by
        rw [← Fintype.prod_sum (fun j : {j : Fin n // j ≠ k} ↦ fun a ↦ w j.1 a)]
        congr 1
        exact (Finset.prod_subtype (Finset.univ.erase k) (fun _ ↦ by simp)
          fun j ↦ ∑ a, w j a).symm

/-- Finite product expectation for independent weights `w k` with `∑ a, w k a = 1`. -/
theorem sum_piProd_mul_sum {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, α k → ℝ) (hw : ∀ k, ∑ a, w k a = 1) (f : ∀ k, α k → ℝ) :
    ∑ σ : ∀ k, α k, (∏ k, w k (σ k)) * (∑ k, f k (σ k)) =
      ∑ k : Fin n, ∑ a, w k a * f k a := by
  rw [finset_product_sum_mul w f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [hw]

/-- Finite product second moment of a centered sum of independent functions with
`∑ a, w k a = 1` and `∑ a, w k a * g k a = 0`. -/
theorem sum_piProd_mul_sum_sq_eq_sum_var {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, α k → ℝ) (hw : ∀ k, ∑ a, w k a = 1)
    (g : ∀ k, α k → ℝ) (hg : ∀ k, ∑ a, w k a * g k a = 0) :
    ∑ σ : ∀ k, α k, (∏ k, w k (σ k)) * (∑ k, g k (σ k)) ^ 2 =
      ∑ k : Fin n, ∑ a, w k a * (g k a) ^ 2 := by
  have hexpand : ∀ σ : ∀ k, α k, (∑ k, g k (σ k)) ^ 2 =
      (∑ k, (g k (σ k)) ^ 2) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, g j (σ j) * g k (σ k) := by
    intro σ
    rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm,
      Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]
  simp_rw [hexpand, mul_add, Finset.sum_add_distrib]
  have hdiag :
      ∑ σ : ∀ k, α k, (∏ k, w k (σ k)) * ∑ k, (g k (σ k)) ^ 2 =
        ∑ k : Fin n, ∑ a, w k a * (g k a) ^ 2 :=
    sum_piProd_mul_sum w hw (fun k a ↦ (g k a) ^ 2)
  have hcross :
      ∑ σ : ∀ k, α k, (∏ k, w k (σ k)) *
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, g j (σ j) * g k (σ k) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    let e₁ := Matrix.piSplitRight j α
    let w' : ∀ m : {m : Fin n // m ≠ j}, α m.1 → ℝ :=
      fun m a ↦ if m.1 = k then w m.1 a * g m.1 a else w m.1 a
    have hfactor : ∀ σ : ∀ m, α m,
        (∏ m, w m (σ m)) * (g j (σ j) * g k (σ k)) =
          (∏ m : {m : Fin n // m ≠ j}, w' m (σ m.1)) * (w j (σ j) * g j (σ j)) := by
      intro σ
      have hk_sub : (⟨k, hkj⟩ : {m : Fin n // m ≠ j}) ∈ Finset.univ := Finset.mem_univ _
      have hprod_split :
          ∏ m : {m : Fin n // m ≠ j}, w' m (σ m.1) =
            (w k (σ k) * g k (σ k)) *
              ∏ m ∈ (Finset.univ : Finset {m : Fin n // m ≠ j}).erase ⟨k, hkj⟩, w m.1 (σ m.1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun m : {m : Fin n // m ≠ j} ↦ w' m (σ m.1))
          hk_sub]
        have hrest :
            ∏ m ∈ (Finset.univ : Finset {m : Fin n // m ≠ j}).erase ⟨k, hkj⟩, w' m (σ m.1) =
              ∏ m ∈ (Finset.univ : Finset {m : Fin n // m ≠ j}).erase ⟨k, hkj⟩, w m.1 (σ m.1) := by
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hmne : m.1 ≠ k := fun hmk ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext hmk)
          simp [w', hmne]
        rw [hrest]; simp only [w', ↓reduceIte]
      have hprod_w :
          ∏ m, w m (σ m) =
            w j (σ j) * ((w k (σ k)) *
              ∏ m ∈ (Finset.univ : Finset {m : Fin n // m ≠ j}).erase ⟨k, hkj⟩, w m.1 (σ m.1)) := by
        rw [Fintype.prod_eq_mul_prod_subtype_ne (fun m ↦ w m (σ m)) j]
        congr 1
        exact (Finset.mul_prod_erase Finset.univ (fun m : {m : Fin n // m ≠ j} ↦ w m.1 (σ m.1))
          hk_sub).symm
      rw [hprod_w, hprod_split]; ring
    simp_rw [hfactor]
    have hprod_split := Fintype.sum_equiv e₁
      (fun σ : ∀ m, α m ↦ (∏ m : {m : Fin n // m ≠ j}, w' m (σ m.1)) * (w j (σ j) * g j (σ j)))
      (fun p : (∀ m : {m : Fin n // m ≠ j}, α m) × α j ↦
        (∏ m : {m : Fin n // m ≠ j}, w' m (p.1 m)) * (w j p.2 * g j p.2))
      (fun σ ↦ by simp [e₁])
    rw [hprod_split, Fintype.sum_prod_type]
    calc ∑ x : ∀ m : {m : Fin n // m ≠ j}, α m,
          ∑ y : α j, (∏ m, w' m (x m)) * (w j y * g j y)
        = ∑ x : ∀ m : {m : Fin n // m ≠ j}, α m,
            (∏ m, w' m (x m)) * ∑ y : α j, w j y * g j y := by
          refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by simp [hg j]
  rw [hdiag, hcross, add_zero]

/-- **Finite-product Chebyshev inequality**: if `w k` are probability weights on `α k` and
`0 < t`, then the product weight of `{σ | t ≤ |∑ k, (f k (σ k) - μ k)|}` is at most
`(∑ k, ∑ a, w k a * (f k a - μ k)^2) / t^2`, where `μ k := ∑ a, w k a * f k a`. -/
theorem sum_piProd_filter_ge_le {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, α k → ℝ) (hw0 : ∀ k a, 0 ≤ w k a) (hw1 : ∀ k, ∑ a, w k a = 1)
    (f : ∀ k, α k → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ σ ∈ Finset.univ.filter (fun σ : ∀ k, α k ↦
        t ≤ |∑ k, (f k (σ k) - ∑ a, w k a * f k a)|), ∏ k, w k (σ k) ≤
      (∑ k : Fin n, ∑ a, w k a * (f k a - ∑ b, w k b * f k b) ^ 2) / t ^ 2 := by
  classical
  set g : ∀ k, α k → ℝ := fun k a ↦ f k a - ∑ b, w k b * f k b
  have hg : ∀ k, ∑ a, w k a * g k a = 0 := fun k ↦ by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1 k, one_mul, sub_self]
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hfilter :
      t ^ 2 * ∑ σ ∈ Finset.univ.filter (fun σ : ∀ k, α k ↦ t ≤ |∑ k, g k (σ k)|),
          ∏ k, w k (σ k) ≤
        ∑ σ ∈ Finset.univ.filter (fun σ : ∀ k, α k ↦ t ≤ |∑ k, g k (σ k)|),
          (∏ k, w k (σ k)) * (∑ k, g k (σ k)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hσ' : t ≤ |∑ k, g k (σ k)| := (Finset.mem_filter.mp hσ).2
    have hsq : t ^ 2 ≤ (∑ k, g k (σ k)) ^ 2 := by
      rw [← sq_abs (∑ k, g k (σ k))]
      exact pow_le_pow_left₀ ht.le hσ' 2
    have hw_prod : 0 ≤ ∏ k, w k (σ k) := Finset.prod_nonneg fun k _ ↦ hw0 k (σ k)
    calc t ^ 2 * ∏ k, w k (σ k) = (∏ k, w k (σ k)) * t ^ 2 := mul_comm _ _
      _ ≤ (∏ k, w k (σ k)) * (∑ k, g k (σ k)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hw_prod
  have hsub :
      ∑ σ ∈ Finset.univ.filter (fun σ : ∀ k, α k ↦ t ≤ |∑ k, g k (σ k)|),
          (∏ k, w k (σ k)) * (∑ k, g k (σ k)) ^ 2 ≤
        ∑ σ : ∀ k, α k, (∏ k, w k (σ k)) * (∑ k, g k (σ k)) ^ 2 := by
    refine Finset.sum_le_univ_sum_of_nonneg fun σ ↦ ?_
    exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ hw0 k (σ k)) (sq_nonneg _)
  have hvar := sum_piProd_mul_sum_sq_eq_sum_var w hw1 g hg
  exact (le_div_iff₀ ht2).mpr (by rw [mul_comm]; exact (hfilter.trans hsub).trans_eq hvar)

/-- For `t ∈ [0, 1]`, $t (\ln t)^2 \le 4 / e^2$. -/
theorem mul_log_sq_le_four_div_exp_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (Real.log t) ^ 2 ≤ 4 / (Real.exp 1) ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_mul]
    positivity
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have key : -(Real.sqrt t * Real.log (Real.sqrt t)) ≤ 1 / Real.exp 1 := by
      have hpos1 : 0 < Real.exp 1 * Real.sqrt t := mul_pos (Real.exp_pos 1) hsqrt_pos
      have hneg := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
      rw [Real.log_inv, Real.log_mul (Real.exp_ne_zero 1) hsqrt_pos.ne', Real.log_exp] at hneg
      have hbd : -Real.log (Real.sqrt t) ≤ (Real.exp 1 * Real.sqrt t)⁻¹ := by linarith
      calc -(Real.sqrt t * Real.log (Real.sqrt t))
          = Real.sqrt t * (-Real.log (Real.sqrt t)) := by ring
        _ ≤ Real.sqrt t * (Real.exp 1 * Real.sqrt t)⁻¹ :=
            mul_le_mul_of_nonneg_left hbd hsqrt_pos.le
        _ = 1 / Real.exp 1 := by field_simp [hsqrt_pos.ne', (Real.exp_pos 1).ne']
    have hnonneg : 0 ≤ -(Real.sqrt t * Real.log (Real.sqrt t)) := by
      simpa [Real.negMulLog_def] using Real.negMulLog_nonneg hsqrt_pos.le hsqrt_le
    have hsq := pow_le_pow_left₀ hnonneg key 2
    have hsqrt_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0
    have hlog_sqrt : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0
    have hcalc : (-(Real.sqrt t * Real.log (Real.sqrt t))) ^ 2 =
        (1 / 4 : ℝ) * (t * (Real.log t) ^ 2) := by
      rw [hlog_sqrt]
      calc (-(Real.sqrt t * (Real.log t / 2))) ^ 2
          = (1 / 4 : ℝ) * ((Real.sqrt t) ^ 2 * (Real.log t) ^ 2) := by ring
        _ = (1 / 4 : ℝ) * (t * (Real.log t) ^ 2) := by rw [hsqrt_sq]
    rw [hcalc, div_pow, one_pow] at hsq
    calc t * (Real.log t) ^ 2 = 4 * ((1 / 4 : ℝ) * (t * (Real.log t) ^ 2)) := by ring
      _ ≤ 4 * (1 / (Real.exp 1) ^ 2) := by linarith
      _ = 4 / (Real.exp 1) ^ 2 := by ring

/-- Uniform second-moment upper bound $\sum_i p_i (\ln p_i)^2 \le |\iota|^3 / e^2$ for any
probability vector `p : ι → ℝ`. -/
theorem sum_mul_log_sq_le_card_cube_div_exp_sq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * (Real.log (p i)) ^ 2 ≤ ((Fintype.card ι : ℝ) ^ 3) / (Real.exp 1) ^ 2 := by
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have hsubsing : Subsingleton ι :=
      Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    have hp_eq : ∀ i : ι, p i = 1 := fun i ↦ by
      rw [← hp1, Fintype.sum_eq_single i fun j hj ↦ absurd (Subsingleton.elim j i) hj]
    have hzero : ∑ i : ι, p i * (Real.log (p i)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hp_eq i]
    rw [hzero]
    positivity
  · have hbound : ∑ i : ι, p i * (Real.log (p i)) ^ 2 ≤
        (Fintype.card ι : ℝ) * (4 / (Real.exp 1) ^ 2) := by
      calc ∑ i : ι, p i * (Real.log (p i)) ^ 2
          ≤ ∑ _i : ι, (4 / (Real.exp 1) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            refine mul_log_sq_le_four_div_exp_sq (hp0 i) ?_
            rw [← hp1]
            exact Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)
        _ = (Fintype.card ι : ℝ) * (4 / (Real.exp 1) ^ 2) := by simp
    have h4 : (Fintype.card ι : ℝ) * 4 ≤ (Fintype.card ι : ℝ) ^ 3 := by
      have hd : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hge
      have hsq : 4 ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Fintype.card ι)]
    have he2 : 0 < (Real.exp 1) ^ 2 := sq_pos_of_pos (Real.exp_pos 1)
    calc ∑ i : ι, p i * (Real.log (p i)) ^ 2
        ≤ (Fintype.card ι : ℝ) * (4 / (Real.exp 1) ^ 2) := hbound
      _ = ((Fintype.card ι : ℝ) * 4) / (Real.exp 1) ^ 2 := by ring
      _ ≤ ((Fintype.card ι : ℝ) ^ 3) / (Real.exp 1) ^ 2 :=
          div_le_div_of_nonneg_right h4 he2.le

/-- Uniform centered second-moment entropy bound for any eigenvalue distribution `p : ι → ℝ`:
$\sum_i p_i (-\ln p_i - H(p))^2 \le \frac{1}{e^2} |\iota|^3$ when `0 ≤ p i` and `∑ i, p i = 1`. -/
theorem sum_mul_negLog_sub_entropy_sq_le {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * (-Real.log (p i) - ∑ j, Real.negMulLog (p j)) ^ 2 ≤
      ((Fintype.card ι : ℝ) ^ 3) / (Real.exp 1) ^ 2 := by
  have hsum_le :
      ∑ i, p i * (-Real.log (p i) - ∑ j, Real.negMulLog (p j)) ^ 2 ≤
        ∑ i, p i * (Real.log (p i)) ^ 2 := by
    set μ := ∑ j, Real.negMulLog (p j)
    have hid :
        ∑ i, p i * (-Real.log (p i) - μ) ^ 2 = (∑ i, p i * (Real.log (p i)) ^ 2) - μ ^ 2 := by
      have hμ_eq : ∑ i, p i * (-Real.log (p i)) = μ := by
        simp only [μ, Real.negMulLog_def]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hexp : ∀ i, p i * (-Real.log (p i) - μ) ^ 2 =
          p i * (Real.log (p i)) ^ 2 - 2 * μ * (p i * (-Real.log (p i))) + p i * μ ^ 2 := by
        intro i; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hμ_eq, hp1, one_mul]
      ring
    rw [hid]
    linarith [sq_nonneg μ]
  exact hsum_le.trans (sum_mul_log_sq_le_card_cube_div_exp_sq hp0 hp1)

end ChebyshevAndEntropyVariance

end Papers.arxiv_2601_12230
