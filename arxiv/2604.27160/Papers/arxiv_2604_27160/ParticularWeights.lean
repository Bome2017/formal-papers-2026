module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27160.SumOperator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Particular Classes of Weights

Formalization of Section 3 (Sections 3.1–3.2) of Michael Gnewuch, Peter Kritzer, and Klaus Ritter,
*Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`),
studying product, POD, and finite-order weights under complete monotonicity and summability in
$\mathcal{S}_{d,C}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_27160.prodWeight`, `Papers.arxiv_2604_27160.IsProductWeight`,
  `Papers.arxiv_2604_27160.Dim.cardInRange`, `Papers.arxiv_2604_27160.podWeight`,
  `Papers.arxiv_2604_27160.IsPODWeightWith`, `Papers.arxiv_2604_27160.IsPODWeight`,
  `Papers.arxiv_2604_27160.IsFiniteOrderWeight`: product, POD, and finite-order weight classes.
* `Papers.arxiv_2604_27160.dksPodWeight`, `Papers.arxiv_2604_27160.invSumOp_prodWeight_eq`,
  `Papers.arxiv_2604_27160.isCompletelyMonotone_prodWeight_iff`,
  `Papers.arxiv_2604_27160.isNullCompletelyMonotone_prodWeight_inf_iff`,
  `Papers.arxiv_2604_27160.invSumOp_prodWeight_eq_zero_iff`,
  `Papers.arxiv_2604_27160.isSigmaContCM_prodWeight_iff_summable`: complete monotonicity (3.1).
* `Papers.arxiv_2604_27160.podWeight_prefix_sum_ge`,
  `Papers.arxiv_2604_27160.podWeight_prefix_sum_le`,
  `Papers.arxiv_2604_27160.isSummableWeight_prodWeight_iff`,
  `Papers.arxiv_2604_27160.isSummableWeight_podWeight_iff_of_lt_decay`,
  `Papers.arxiv_2604_27160.isSummableWeight_podWeight_of_eq_decay`,
  `Papers.arxiv_2604_27160.isSummableWeight_of_isFiniteOrderWeight_iff`: summability (3.2).

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`, lines
1256–1678): Definitions (i)–(iii) (lines 1261–1298); Section 3.1 Remark
`\label{pod_weights_form_DKS}` and Proposition `\label{l5}`; Section 3.2 Lemma `\label{prel4}`
and Proposition `\label{l4}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2604_27160

/-! ### Product, POD, and Finite-Order Weights -/

private lemma even_pow_nonneg (C : ℝ) (k : ℕ) : 0 ≤ C ^ (2 * k) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg C) k

private lemma finset_prod_rpow_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product weight family $\gamma_u = \prod_{j \in u} \gamma_j$ on $\mathcal{U}_d$. -/
def prodWeight {d : Dim} (γ_seq : Coord d → ℝ) (u : Subset d) : ℝ := ∏ j ∈ u, γ_seq j
theorem prodWeight_def {d : Dim} (γ_seq : Coord d → ℝ) :
    prodWeight γ_seq = fun u ↦ ∏ j ∈ u, γ_seq j := by rfl
@[simp, grind =] theorem prodWeight_apply {d : Dim} (γ_seq : Coord d → ℝ) (u : Subset d) :
    prodWeight γ_seq u = ∏ j ∈ u, γ_seq j := by rfl
/-- Empty-set evaluation $\gamma_\emptyset = 1$ for product weights. -/
theorem prodWeight_empty {d : Dim} (γ_seq : Coord d → ℝ) : prodWeight γ_seq ∅ = 1 := by
  simp [prodWeight_apply]
/-- Singleton evaluation $\gamma_{\{j\}} = \gamma_j$ for product weights. -/
theorem prodWeight_singleton {d : Dim} (γ_seq : Coord d → ℝ) (j : Coord d) :
    prodWeight γ_seq {j} = γ_seq j := by simp [prodWeight_apply]
/-- Disjoint-union multiplicativity for `prodWeight`. -/
theorem prodWeight_union_of_disjoint {d : Dim} (γ_seq : Coord d → ℝ) {u v : Subset d}
    (huv : Disjoint u v) : prodWeight γ_seq (u ∪ v) = prodWeight γ_seq u * prodWeight γ_seq v := by
  simpa only [prodWeight_apply] using Finset.prod_union huv
/-- Insertion multiplicativity for `prodWeight`. -/
theorem prodWeight_insert_of_notMem {d : Dim} (γ_seq : Coord d → ℝ) {j : Coord d} {u : Subset d}
    (hj : j ∉ u) : prodWeight γ_seq (insert j u) = γ_seq j * prodWeight γ_seq u := by
  simpa only [prodWeight_apply] using Finset.prod_insert hj
/-- Coordinate scaling $c^{|u|} \prod_{j \in u} \gamma_j = \prod_{j \in u} (c \gamma_j)$. -/
theorem pow_card_mul_prodWeight {d : Dim} (c : ℝ) (γ_seq : Coord d → ℝ) (u : Subset d) :
    c ^ u.card * prodWeight γ_seq u = prodWeight (fun j ↦ c * γ_seq j) u := by
  simp [prodWeight_apply, Finset.prod_mul_distrib]
/-- Nonnegative coordinate sequences induce weights in $\mathcal{W}_d$. -/
theorem prodWeight_isWeight {d : Dim} {γ_seq : Coord d → ℝ} (hγ : ∀ j, 0 ≤ γ_seq j) :
    IsWeight (prodWeight γ_seq) :=
  isWeight_iff.mpr fun _ ↦ Finset.prod_nonneg fun j _ ↦ hγ j
/-- Power identity $(\prod_{j \in u} \gamma_j)^p = \prod_{j \in u} \gamma_j^p$. -/
theorem prodWeight_rpow {d : Dim} {γ_seq : Coord d → ℝ} (hγ : ∀ j, 0 ≤ γ_seq j) (p : ℝ)
    (u : Subset d) : prodWeight γ_seq u ^ p = prodWeight (fun j ↦ γ_seq j ^ p) u := by
  simpa only [prodWeight_apply] using finset_prod_rpow_nonneg u (fun j _ ↦ hγ j) p

/-- Product weights $\gamma_u = \prod_{j \in u} \gamma_j$ with non-increasing $\gamma_j \ge 0$. -/
def IsProductWeight {d : Dim} (γ : Subset d → ℝ) : Prop :=
  ∃ γ_seq : Coord d → ℝ, (∀ j, 0 ≤ γ_seq j) ∧ Antitone γ_seq ∧ γ = prodWeight γ_seq
theorem isProductWeight_def {d : Dim} (γ : Subset d → ℝ) : IsProductWeight γ ↔
    ∃ γ_seq : Coord d → ℝ, (∀ j, 0 ≤ γ_seq j) ∧ Antitone γ_seq ∧ γ = prodWeight γ_seq := by rfl
@[simp, grind =] theorem isProductWeight_iff {d : Dim} {γ : Subset d → ℝ} : IsProductWeight γ ↔
    ∃ γ_seq : Coord d → ℝ, (∀ j, 0 ≤ γ_seq j) ∧ Antitone γ_seq ∧ γ = prodWeight γ_seq := by rfl
/-- Every product weight belongs to $\mathcal{W}_d$. -/
theorem IsProductWeight.isWeight {d : Dim} {γ : Subset d → ℝ} (h : IsProductWeight γ) :
    IsWeight γ := by obtain ⟨γ_seq, hnonneg, _, rfl⟩ := h; exact prodWeight_isWeight hnonneg
/-- Product weights are closed under $\gamma \mapsto \gamma^{1/\tau}$ for $\tau > 0$. -/
theorem IsProductWeight.rpow {d : Dim} {γ : Subset d → ℝ} (h : IsProductWeight γ) {τ : ℝ}
    (hτ : 0 < τ) : IsProductWeight (fun u ↦ γ u ^ (1 / τ)) := by
  obtain ⟨γ_seq, h0, hanti, rfl⟩ := h
  refine isProductWeight_iff.mpr ⟨fun j ↦ γ_seq j ^ (1 / τ), fun j ↦ Real.rpow_nonneg (h0 j) _,
    fun _ _ hij ↦ Real.rpow_le_rpow (h0 _) (hanti hij) (one_div_pos.mpr hτ).le, ?_⟩
  ext u; exact prodWeight_rpow h0 (1 / τ) u

/-- Cardinality range predicate $k \in [d] \cup \{0\}$. -/
def Dim.cardInRange (d : Dim) (k : ℕ) : Prop := match d with | .fin n => k ≤ n | .inf => True
theorem Dim.cardInRange_def (d : Dim) (k : ℕ) :
    d.cardInRange k ↔ match d with | .fin n => k ≤ n | .inf => True := by rfl
@[simp, grind =] theorem Dim.cardInRange_fin (n : ℕ+) (k : ℕ) :
    (Dim.fin n).cardInRange k ↔ k ≤ n := by rfl
@[simp, grind =] theorem Dim.cardInRange_inf (k : ℕ) : Dim.inf.cardInRange k ↔ True := by rfl
/-- `0` lies in `d.cardInRange` for every dimension `d`. -/
theorem Dim.cardInRange_zero (d : Dim) : d.cardInRange 0 := by cases d <;> simp
/-- `1` lies in `d.cardInRange` for every dimension `d`. -/
theorem Dim.cardInRange_one (d : Dim) : d.cardInRange 1 := by
  cases d with | fin n => exact (one_le : (1 : ℕ+) ≤ n) | inf => simp
/-- Every subset cardinality `u.card` lies in `d.cardInRange`. -/
theorem Dim.cardInRange_card {d : Dim} (u : Subset d) : d.cardInRange u.card := by
  cases d with | fin n => simpa using u.card_le_univ | inf => simp

/-- Product and order-dependent (POD) weight $\gamma_u = \Gamma_{|u|} \prod_{j \in u} \gamma_j$. -/
def podWeight {d : Dim} (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ) (u : Subset d) : ℝ :=
  Γ u.card * ∏ j ∈ u, γ_seq j
theorem podWeight_def {d : Dim} (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ) :
    podWeight Γ γ_seq = fun u ↦ Γ u.card * ∏ j ∈ u, γ_seq j := by rfl
@[simp, grind =] theorem podWeight_apply {d : Dim} (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ)
    (u : Subset d) : podWeight Γ γ_seq u = Γ u.card * ∏ j ∈ u, γ_seq j := by rfl
/-- Empty-set evaluation $\gamma_\emptyset = \Gamma_0$ for POD weights. -/
theorem podWeight_empty {d : Dim} (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ) :
    podWeight Γ γ_seq ∅ = Γ 0 := by simp [podWeight_apply]
/-- Singleton evaluation $\gamma_{\{j\}} = \Gamma_1 \gamma_j$ for POD weights. -/
theorem podWeight_singleton {d : Dim} (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ) (j : Coord d) :
    podWeight Γ γ_seq {j} = Γ 1 * γ_seq j := by simp [podWeight_apply]
theorem podWeight_eq_prodWeight_of_const_one {d : Dim} (γ_seq : Coord d → ℝ) :
    podWeight (fun _ ↦ 1) γ_seq = prodWeight γ_seq := by ext u; simp [podWeight_apply]
theorem podWeight_rpow {d : Dim} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (hΓ : ∀ k, d.cardInRange k → 0 ≤ Γ k) (hγ : ∀ j, 0 ≤ γ_seq j) (p : ℝ) (u : Subset d) :
    podWeight Γ γ_seq u ^ p = podWeight (fun k ↦ Γ k ^ p) (fun j ↦ γ_seq j ^ p) u := by
  rw [podWeight_apply, podWeight_apply, Real.mul_rpow (hΓ u.card (d.cardInRange_card u))
    (Finset.prod_nonneg fun j _ ↦ hγ j), finset_prod_rpow_nonneg u (fun j _ ↦ hγ j) p]

/-- Explicit parameter predicate for POD weights with factorial growth parameters $a, C_a > 0$. -/
def IsPODWeightWith {d : Dim} (a C_a : ℝ) (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ) : Prop :=
  0 < a ∧ 0 < C_a ∧ (∀ k, d.cardInRange k → 0 ≤ Γ k) ∧
    (∀ k, d.cardInRange k → Γ k ≤ C_a * (k.factorial : ℝ) ^ a) ∧
    (∀ j, 0 ≤ γ_seq j) ∧ Antitone γ_seq
theorem isPODWeightWith_def {d : Dim} (a C_a : ℝ) (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ) :
    IsPODWeightWith a C_a Γ γ_seq ↔ 0 < a ∧ 0 < C_a ∧ (∀ k, d.cardInRange k → 0 ≤ Γ k) ∧
      (∀ k, d.cardInRange k → Γ k ≤ C_a * (k.factorial : ℝ) ^ a) ∧
      (∀ j, 0 ≤ γ_seq j) ∧ Antitone γ_seq := by rfl
@[simp, grind =] theorem isPODWeightWith_iff {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ}
    {γ_seq : Coord d → ℝ} : IsPODWeightWith a C_a Γ γ_seq ↔
      0 < a ∧ 0 < C_a ∧ (∀ k, d.cardInRange k → 0 ≤ Γ k) ∧
        (∀ k, d.cardInRange k → Γ k ≤ C_a * (k.factorial : ℝ) ^ a) ∧
        (∀ j, 0 ≤ γ_seq j) ∧ Antitone γ_seq := by rfl
theorem IsPODWeightWith.a_pos {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) : 0 < a := h.1
theorem IsPODWeightWith.C_a_pos {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) : 0 < C_a := h.2.1
theorem IsPODWeightWith.Gamma_nonneg {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) {k : ℕ} (hk : d.cardInRange k) : 0 ≤ Γ k := h.2.2.1 k hk
theorem IsPODWeightWith.Gamma_le {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) {k : ℕ} (hk : d.cardInRange k) :
    Γ k ≤ C_a * (k.factorial : ℝ) ^ a := h.2.2.2.1 k hk
theorem IsPODWeightWith.gamma_nonneg {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) (j : Coord d) : 0 ≤ γ_seq j := h.2.2.2.2.1 j
theorem IsPODWeightWith.gamma_antitone {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) : Antitone γ_seq := h.2.2.2.2.2
theorem IsPODWeightWith.isWeight {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) : IsWeight (podWeight Γ γ_seq) :=
  isWeight_iff.mpr fun u ↦ mul_nonneg (h.Gamma_nonneg (d.cardInRange_card u))
    (Finset.prod_nonneg fun j _ ↦ h.gamma_nonneg j)
theorem IsPODWeightWith.of_prodWeight {d : Dim} {γ_seq : Coord d → ℝ}
    (hnonneg : ∀ j, 0 ≤ γ_seq j) (hanti : Antitone γ_seq) {a : ℝ} (ha : 0 < a) :
    IsPODWeightWith a 1 (fun _ ↦ 1) γ_seq :=
  isPODWeightWith_iff.mpr ⟨ha, zero_lt_one, fun _ _ ↦ zero_le_one, fun k _ ↦ by
    rw [one_mul]; exact Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos k) ha.le,
    hnonneg, hanti⟩
theorem IsPODWeightWith.rpow {d : Dim} {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ}
    (h : IsPODWeightWith a C_a Γ γ_seq) {τ : ℝ} (hτ : 0 < τ) :
    IsPODWeightWith (a / τ) (C_a ^ (1 / τ)) (fun k ↦ Γ k ^ (1 / τ))
      (fun j ↦ γ_seq j ^ (1 / τ)) := by
  have hp : 0 < 1 / τ := one_div_pos.mpr hτ
  refine isPODWeightWith_iff.mpr ⟨div_pos h.a_pos hτ, Real.rpow_pos_of_pos h.C_a_pos _,
    fun k hk ↦ Real.rpow_nonneg (h.Gamma_nonneg hk) _, fun k hk ↦ ?_,
    fun j ↦ Real.rpow_nonneg (h.gamma_nonneg j) _,
    fun _ _ hij ↦ Real.rpow_le_rpow (h.gamma_nonneg _) (h.gamma_antitone hij) hp.le⟩
  exact (Real.rpow_le_rpow (h.Gamma_nonneg hk) (h.Gamma_le hk) hp.le).trans_eq <| by
    rw [Real.mul_rpow h.C_a_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]

/-- In finite dimension $d \in \mathbb{N}_+$, the factorial bound $\Gamma_k \le C_a (k!)^a$ holds
automatically for any nonnegative $(\Gamma_k)_{k \le d}$ and any $a > 0$. -/
theorem exists_pod_factorial_bound_fin (n : ℕ+) {Γ : ℕ → ℝ}
    (hΓ : ∀ k, (Dim.fin n).cardInRange k → 0 ≤ Γ k) {a : ℝ} (ha : 0 < a) :
    ∃ C_a > 0, ∀ k, (Dim.fin n).cardInRange k → Γ k ≤ C_a * (k.factorial : ℝ) ^ a := by
  let C_a : ℝ := 1 + ∑ k ∈ Finset.range ((n : ℕ) + 1), Γ k
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range ((n : ℕ) + 1), Γ k :=
    Finset.sum_nonneg fun k hk ↦ hΓ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine ⟨C_a, by linarith, fun k hk ↦ ?_⟩
  have hle : Γ k ≤ C_a * 1 := by
    have := Finset.single_le_sum (fun i hi ↦ hΓ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    dsimp [C_a]; linarith
  exact hle.trans (mul_le_mul_of_nonneg_left
    (Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos k) ha.le) (by dsimp [C_a]; linarith))

/-- Existential predicate characterizing POD weights. -/
def IsPODWeight {d : Dim} (γ : Subset d → ℝ) : Prop :=
  ∃ (a C_a : ℝ) (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ),
    IsPODWeightWith a C_a Γ γ_seq ∧ γ = podWeight Γ γ_seq
theorem isPODWeight_def {d : Dim} (γ : Subset d → ℝ) : IsPODWeight γ ↔
    ∃ (a C_a : ℝ) (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ),
      IsPODWeightWith a C_a Γ γ_seq ∧ γ = podWeight Γ γ_seq := by rfl
@[simp, grind =] theorem isPODWeight_iff {d : Dim} {γ : Subset d → ℝ} : IsPODWeight γ ↔
    ∃ (a C_a : ℝ) (Γ : ℕ → ℝ) (γ_seq : Coord d → ℝ),
      IsPODWeightWith a C_a Γ γ_seq ∧ γ = podWeight Γ γ_seq := by rfl
theorem IsProductWeight.isPODWeight {d : Dim} {γ : Subset d → ℝ} (h : IsProductWeight γ) :
    IsPODWeight γ := by
  obtain ⟨γ_seq, h0, hanti, rfl⟩ := h
  exact isPODWeight_iff.mpr ⟨1, 1, fun _ ↦ 1, γ_seq,
    IsPODWeightWith.of_prodWeight h0 hanti zero_lt_one,
    (podWeight_eq_prodWeight_of_const_one γ_seq).symm⟩
theorem IsPODWeight.isWeight {d : Dim} {γ : Subset d → ℝ} (h : IsPODWeight γ) : IsWeight γ := by
  obtain ⟨_, _, _, _, hpod, rfl⟩ := h; exact hpod.isWeight
theorem IsPODWeight.rpow {d : Dim} {γ : Subset d → ℝ} (h : IsPODWeight γ) {τ : ℝ} (hτ : 0 < τ) :
    IsPODWeight (fun u ↦ γ u ^ (1 / τ)) := by
  obtain ⟨a, C_a, Γ, γ_seq, hpod, rfl⟩ := h
  refine isPODWeight_iff.mpr ⟨a / τ, C_a ^ (1 / τ), fun k ↦ Γ k ^ (1 / τ),
    fun j ↦ γ_seq j ^ (1 / τ), hpod.rpow hτ, ?_⟩
  ext u; exact podWeight_rpow (fun _ hk ↦ hpod.Gamma_nonneg hk) hpod.gamma_nonneg (1 / τ) u

/-- Finite-order weights of order $\omega \in \mathbb{N}$ ($\gamma_u = 0$ when $|u| > \omega$). -/
def IsFiniteOrderWeight {d : Dim} (ω : ℕ) (γ : Subset d → ℝ) : Prop :=
  IsWeight γ ∧ ∀ u : Subset d, ω < u.card → γ u = 0
theorem isFiniteOrderWeight_def {d : Dim} (ω : ℕ) (γ : Subset d → ℝ) :
    IsFiniteOrderWeight ω γ ↔ IsWeight γ ∧ ∀ u : Subset d, ω < u.card → γ u = 0 := by rfl
@[simp, grind =] theorem isFiniteOrderWeight_iff {d : Dim} {ω : ℕ} {γ : Subset d → ℝ} :
    IsFiniteOrderWeight ω γ ↔ IsWeight γ ∧ ∀ u : Subset d, ω < u.card → γ u = 0 := by rfl
theorem IsFiniteOrderWeight.isWeight {d : Dim} {ω : ℕ} {γ : Subset d → ℝ}
    (h : IsFiniteOrderWeight ω γ) : IsWeight γ := h.1
theorem IsFiniteOrderWeight.eq_zero_of_lt_card {d : Dim} {ω : ℕ} {γ : Subset d → ℝ}
    (h : IsFiniteOrderWeight ω γ) {u : Subset d} (hu : ω < u.card) : γ u = 0 := h.2 u hu
theorem IsFiniteOrderWeight.mono {d : Dim} {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂) {γ : Subset d → ℝ}
    (h : IsFiniteOrderWeight ω₁ γ) : IsFiniteOrderWeight ω₂ γ :=
  isFiniteOrderWeight_iff.mpr ⟨h.1, fun u hu ↦ h.2 u (hω.trans_lt hu)⟩
theorem IsFiniteOrderWeight.rpow {d : Dim} {ω : ℕ} {γ : Subset d → ℝ}
    (h : IsFiniteOrderWeight ω γ) {τ : ℝ} (hτ : 0 < τ) :
    IsFiniteOrderWeight ω (fun u ↦ γ u ^ (1 / τ)) :=
  isFiniteOrderWeight_iff.mpr ⟨h.isWeight.rpow (1 / τ), fun u hu ↦ by
    rw [h.eq_zero_of_lt_card hu, Real.zero_rpow (one_div_pos.mpr hτ).ne']⟩

/-! ### Section 3.1: Complete Monotonicity -/

/-- Explicit finite-order weights of order $1$ need not be antitone or completely monotone. -/
theorem exists_finiteOrderWeight_one_not_completelyMonotone {d : Dim} :
    ∃ γ : Subset d → ℝ, IsFiniteOrderWeight 1 γ ∧ ¬ Antitone γ ∧ ¬ IsCompletelyMonotone γ := by
  let γ : Subset d → ℝ := fun u ↦ if u.card = 1 then 1 else 0
  have hfo : IsFiniteOrderWeight 1 γ := isFiniteOrderWeight_iff.mpr
    ⟨isWeight_iff.mpr fun _ ↦ by dsimp [γ]; split_ifs <;> norm_num,
      fun _ hu ↦ by dsimp [γ]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)⟩
  have hna : ¬ Antitone γ := fun hanti ↦ by
    have := hanti (Finset.empty_subset ({⊥} : Subset d))
    have h0 : γ ∅ = 0 := by simp [γ]
    have h1 : γ {⊥} = 1 := by simp [γ]
    linarith
  exact ⟨γ, hfo, hna, fun hcm ↦ hna hcm.antitone⟩

/-- DKS-type POD weights $\gamma_u = ((|u| + \ell)!)^a \prod_{j \in u} \gamma_j$. -/
noncomputable def dksPodWeight {d : Dim} (a : ℝ) (ℓ : ℕ) (γ_seq : Coord d → ℝ) (u : Subset d) :
    ℝ := ((u.card + ℓ).factorial : ℝ) ^ a * ∏ j ∈ u, γ_seq j
theorem dksPodWeight_def {d : Dim} (a : ℝ) (ℓ : ℕ) (γ_seq : Coord d → ℝ) :
    dksPodWeight a ℓ γ_seq = fun u ↦ ((u.card + ℓ).factorial : ℝ) ^ a * ∏ j ∈ u, γ_seq j := by rfl
@[simp, grind =] theorem dksPodWeight_apply {d : Dim} (a : ℝ) (ℓ : ℕ) (γ_seq : Coord d → ℝ)
    (u : Subset d) :
    dksPodWeight a ℓ γ_seq u = ((u.card + ℓ).factorial : ℝ) ^ a * ∏ j ∈ u, γ_seq j := by rfl

private lemma add_factorial_le_pow (k ℓ : ℕ) :
    (k + ℓ).factorial ≤ (ℓ + 1).factorial * k.factorial ^ (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Nat.zero_add, Nat.factorial_zero, one_pow, mul_one, Nat.factorial_succ (m + 1)]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hf : k + m + 1 ≤ (m + 2) * k.factorial := (show k + m + 1 ≤ (m + 2) * k by nlinarith
        ).trans (Nat.mul_le_mul_left _ (Nat.self_le_factorial k))
      calc (k + (m + 1)).factorial = (k + m + 1) * (k + m).factorial := by
            rw [← Nat.add_assoc, Nat.factorial_succ]
        _ ≤ ((m + 2) * k.factorial) * ((m + 1).factorial * k.factorial ^ (m + 1)) :=
            Nat.mul_le_mul hf ih
        _ = (m + 2).factorial * k.factorial ^ (m + 2) := by
            rw [Nat.factorial_succ (m + 1), pow_succ]; ring

/-- Every `dksPodWeight` with $a > 0$ and nonnegative non-increasing $\gamma$ is a POD weight. -/
theorem isPODWeight_dksPodWeight {d : Dim} {a : ℝ} (ha : 0 < a) (ℓ : ℕ) {γ_seq : Coord d → ℝ}
    (hnonneg : ∀ j, 0 ≤ γ_seq j) (hanti : Antitone γ_seq) :
    IsPODWeight (dksPodWeight a ℓ γ_seq) := by
  refine isPODWeight_iff.mpr ⟨a * ((ℓ : ℝ) + 1), (((ℓ + 1).factorial : ℝ) ^ a),
    fun k ↦ ((k + ℓ).factorial : ℝ) ^ a, γ_seq, isPODWeightWith_iff.mpr
    ⟨mul_pos ha (by positivity), Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos _) _,
      fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _, fun k _ ↦ ?_, hnonneg, hanti⟩,
    by ext u; simp⟩
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (add_factorial_le_pow k ℓ)) ha.le).trans_eq ?_
  push_cast; rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_natCast (k.factorial : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]; push_cast; ring_nf

/-- For strictly positive coordinate weights and $s \in [d]$, comparing $v = [s] \setminus \{1\}$
and $w = [s]$ under `dksPodWeight` is equivalent to $\gamma_1 \le 1 / (s + \ell)^a$. -/
theorem dksPodWeight_prefix_le_erase_bot_iff {d : Dim} (a : ℝ) (ℓ : ℕ)
    {γ_seq : Coord d → ℝ} (hpos : ∀ j, 0 < γ_seq j) (s : Coord d) :
    dksPodWeight a ℓ γ_seq (prefixSet d s) ≤
      dksPodWeight a ℓ γ_seq ((prefixSet d s).erase ⊥) ↔
      γ_seq ⊥ ≤ 1 / (((s.1 : ℕ) : ℝ) + ℓ) ^ a := by
  set v := (prefixSet d s).erase ⊥
  have hins : insert (⊥ : Coord d) v = prefixSet d s :=
    Finset.insert_erase (mem_prefixSet_iff.mpr bot_le)
  have hcard_v : v.card + 1 = (s.1 : ℕ) := by
    rw [← Finset.card_insert_of_notMem (Finset.notMem_erase _ _), hins, card_prefixSet]
  have hfac : ((prefixSet d s).card + ℓ).factorial = ((s.1 : ℕ) + ℓ) * (v.card + ℓ).factorial := by
    rw [card_prefixSet, show (s.1 : ℕ) + ℓ = (v.card + ℓ) + 1 by omega, Nat.factorial_succ]
  have hs_base : (0 : ℝ) < ((s.1 : ℕ) : ℝ) + ℓ := by exact_mod_cast Nat.add_pos_left s.1.pos ℓ
  have hv_pos : 0 < dksPodWeight a ℓ γ_seq v := mul_pos
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos _) _)
    (Finset.prod_pos fun j _ ↦ hpos j)
  have hrel : dksPodWeight a ℓ γ_seq (prefixSet d s) =
      ((((s.1 : ℕ) : ℝ) + ℓ) ^ a * γ_seq ⊥) * dksPodWeight a ℓ γ_seq v := by
    rw [dksPodWeight_apply, hfac, ← hins, Finset.prod_insert (Finset.notMem_erase _ _),
      dksPodWeight_apply]; push_cast; rw [Real.mul_rpow hs_base.le (Nat.cast_nonneg _)]; ring
  rw [hrel, mul_le_iff_le_one_left hv_pos, ← le_div_iff₀' (Real.rpow_pos_of_pos hs_base a)]

/-- In finite dimension $d \in \mathbb{N}_+$, complete monotonicity of `dksPodWeight` forces
$\gamma_i \le 1 / (d + \ell)^a$ for every coordinate $i \in [d]$. -/
theorem dksPodWeight_le_of_isCompletelyMonotone_fin {n : ℕ+} (a : ℝ) (ℓ : ℕ)
    {γ_seq : Coord (.fin n) → ℝ} (hpos : ∀ j, 0 < γ_seq j) (hanti : Antitone γ_seq)
    (hcm : IsCompletelyMonotone (dksPodWeight a ℓ γ_seq)) (i : Coord (.fin n)) :
    γ_seq i ≤ 1 / ((n : ℝ) + ℓ) ^ a := by
  let top : Coord (.fin n) := Coord.mkFin n le_rfl
  exact (hanti bot_le).trans <| by
    simpa [top] using (dksPodWeight_prefix_le_erase_bot_iff a ℓ hpos top).mp
      (hcm.antitone (Finset.erase_subset ⊥ (prefixSet (.fin n) top)))

/-- In infinite dimension $d = \infty$, strictly positive `dksPodWeight` families with $a > 0$ are
never antitone and hence never completely monotone. -/
theorem not_antitone_and_not_cm_dksPodWeight_inf {a : ℝ} (ha : 0 < a) (ℓ : ℕ)
    {γ_seq : Coord .inf → ℝ} (hpos : ∀ j, 0 < γ_seq j) :
    ¬ Antitone (dksPodWeight a ℓ γ_seq) ∧ ¬ IsCompletelyMonotone (dksPodWeight a ℓ γ_seq) := by
  have hna : ¬ Antitone (dksPodWeight a ℓ γ_seq) := fun hanti ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / γ_seq ⊥) ^ (1 / a))
    let s : Coord .inf := Coord.mkInf N.succPNat
    have hs_base : (0 : ℝ) < ((s.1 : ℕ) : ℝ) + ℓ := by exact_mod_cast Nat.add_pos_left s.1.pos ℓ
    have hle := (dksPodWeight_prefix_le_erase_bot_iff a ℓ hpos s).mp
      (hanti (Finset.erase_subset ⊥ (prefixSet .inf s)))
    have hs_gt : (1 / γ_seq ⊥) ^ (1 / a) < ((s.1 : ℕ) : ℝ) + ℓ := by
      have : (N : ℝ) ≤ ((s.1 : ℕ) : ℝ) := by
        simp only [s, Coord.val_mkInf, Nat.succPNat_coe]; exact_mod_cast Nat.le_succ N
      linarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
    have hpow : 1 / γ_seq ⊥ < (((s.1 : ℕ) : ℝ) + ℓ) ^ a := by
      have h10 := one_div_nonneg.mpr (hpos ⊥).le
      calc 1 / γ_seq ⊥ = ((1 / γ_seq ⊥) ^ (1 / a)) ^ a := by
            rw [← Real.rpow_mul h10, one_div_mul_cancel ha.ne', Real.rpow_one]
        _ < (((s.1 : ℕ) : ℝ) + ℓ) ^ a := Real.rpow_lt_rpow (Real.rpow_nonneg h10 _) hs_gt ha
    linarith [(one_div_lt (Real.rpow_pos_of_pos hs_base a) (hpos ⊥)).mpr hpow]
  exact ⟨hna, fun hcm ↦ hna hcm.antitone⟩

/-- Difference-operator factorization
$(\Delta_v \gamma)_u = \gamma_u \prod_{j \in v} (1 - \gamma_j)$ for product weights whenever
$u \cap v = \emptyset$. -/
theorem diffOp_prodWeight_of_disjoint {d : Dim} (γ_seq : Coord d → ℝ) {u v : Subset d}
    (huv : Disjoint u v) :
    diffOp v (prodWeight γ_seq) u = prodWeight γ_seq u * ∏ j ∈ v, (1 - γ_seq j) := by
  induction v using Finset.induction_on generalizing u with
  | empty => simp
  | @insert s v hs ih =>
    have huv' : Disjoint u v := huv.mono_right (Finset.subset_insert s v)
    rw [diffOp_insert, ih huv', ih (Finset.disjoint_insert_left.mpr ⟨hs, huv'⟩),
      prodWeight_insert_of_notMem _ (Finset.disjoint_right.mp huv (Finset.mem_insert_self s v)),
      Finset.prod_insert hs]; ring

/-- Complete monotonicity for product weights:
$\gamma \in \mathcal{M}_d \iff \forall j \in [d],\, 0 \le \gamma_j \le 1$. -/
theorem isCompletelyMonotone_prodWeight_iff {d : Dim} {γ_seq : Coord d → ℝ} :
    IsCompletelyMonotone (prodWeight γ_seq) ↔ ∀ j : Coord d, 0 ≤ γ_seq j ∧ γ_seq j ≤ 1 := by
  refine ⟨fun hcm j ↦ ?_, fun h01 ↦ isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ ?_⟩
  · have hd := hcm.diffOp_nonneg {j} ∅
    rw [diffOp_prodWeight_of_disjoint γ_seq (Finset.disjoint_empty_left {j}), prodWeight_empty,
      one_mul, Finset.prod_singleton] at hd
    exact ⟨by simpa using hcm.nonneg {j}, sub_nonneg.mp hd⟩
  · by_cases huv : Disjoint u v
    · rw [diffOp_prodWeight_of_disjoint γ_seq huv, prodWeight_apply]
      exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (h01 j).1)
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (h01 j).2)
    · rw [diffOp_eq_zero_of_not_disjoint _ huv]

/-- For completely monotone product weights in infinite dimension,
$\gamma \in \mathcal{N}_\infty \iff \lim_{j \to \infty} \gamma_j = 0$. -/
theorem isNullCompletelyMonotone_prodWeight_inf_iff {γ_seq : Coord .inf → ℝ}
    (hcm : IsCompletelyMonotone (prodWeight γ_seq)) :
    IsNullCompletelyMonotone (prodWeight γ_seq) ↔ Filter.Tendsto γ_seq Filter.atTop (nhds 0) := by
  rw [isNullCompletelyMonotone_inf_iff, and_iff_right hcm, tendsto_directedFilter_nhds_iff,
    Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨Coord.mkInf N.succPNat, fun j hj ↦ ?_⟩
    have h1 : (N.succPNat : ℕ) ≤ (j.1 : ℕ) := hj
    simpa using hN {j} (by simp only [maxIdx_singleton, Nat.succPNat_coe] at h1 ⊢; omega)
  · obtain ⟨j₀, hj₀⟩ := h ε hε
    refine ⟨j₀.1, fun u hu ↦ ?_⟩
    have hne : u.Nonempty := maxIdx_pos_iff.mp (lt_of_lt_of_le j₀.1.pos hu)
    obtain ⟨s, hs_mem, hs_sup⟩ := u.exists_mem_eq_sup' hne (fun j ↦ (j.1 : ℕ))
    have hs_eq : (s.1 : ℕ) = maxIdx u := by rw [maxIdx_def, ← Finset.sup'_eq_sup hne, hs_sup]
    have hs_lt := hj₀ s (show (j₀.1 : ℕ) ≤ (s.1 : ℕ) by omega)
    rw [dist_zero_right, Real.norm_of_nonneg (by simpa using hcm.nonneg {s})] at hs_lt
    rw [dist_zero_right, Real.norm_of_nonneg (hcm.nonneg u)]
    exact (show prodWeight γ_seq u ≤ γ_seq s by
      simpa using hcm.antitone (Finset.singleton_subset_iff.mpr hs_mem)).trans_lt hs_lt

private lemma prod_mem_Icc_zero_one {α : Type*} (F : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ F, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ (∏ i ∈ F, f i) ∧ (∏ i ∈ F, f i) ≤ 1 :=
  Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩)
    ⟨zero_le_one, le_rfl⟩ hf

private lemma hasProd_ciInf_of_mem_Icc {α : Type*} {f : α → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    HasProd f (⨅ F : Finset α, ∏ i ∈ F, f i) := by
  classical
  have h01 : ∀ F : Finset α, 0 ≤ (∏ i ∈ F, f i) ∧ (∏ i ∈ F, f i) ≤ 1 :=
    fun F ↦ prod_mem_Icc_zero_one F fun i _ ↦ hf i
  exact tendsto_atTop_ciInf (fun F₁ F₂ h12 ↦ by
      rw [← Finset.prod_sdiff h12]; exact mul_le_of_le_one_left (h01 F₁).1 (h01 _).2)
    ⟨0, Set.forall_mem_range.mpr fun F ↦ (h01 F).1⟩

/-- Any coordinate sequence in $[0, 1]$ has a convergent unconditional product
$\prod_{j \in [d]} (1 - \gamma_j) \in [0, 1]$. -/
theorem multipliable_one_sub_of_mem_Icc {d : Dim} {γ_seq : Coord d → ℝ}
    (h01 : ∀ j, 0 ≤ γ_seq j ∧ γ_seq j ≤ 1) : Multipliable (fun j : Coord d ↦ 1 - γ_seq j) :=
  (hasProd_ciInf_of_mem_Icc fun j ↦
    ⟨sub_nonneg.mpr (h01 j).2, sub_le_self _ (h01 j).1⟩).multipliable

private lemma prod_one_sub_le_exp_neg_sum {α : Type*} (F : Finset α) {g : α → ℝ}
    (hg : ∀ i ∈ F, g i ≤ 1) : ∏ i ∈ F, (1 - g i) ≤ Real.exp (-∑ i ∈ F, g i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-g a)])
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hg i (Finset.mem_insert_of_mem hi)))
      (Real.exp_nonneg _)

private lemma tprod_one_sub_mem_Icc_and_le_prod {α : Type*} {g : α → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    (0 ≤ ∏' i, (1 - g i) ∧ (∏' i, (1 - g i)) ≤ 1) ∧
      ∀ F : Finset α, (∏' i, (1 - g i)) ≤ ∏ i ∈ F, (1 - g i) := by
  rw [(hasProd_ciInf_of_mem_Icc fun i ↦
    ⟨sub_nonneg.mpr (hg i).2, sub_le_self _ (hg i).1⟩).tprod_eq]
  have hle : ∀ F : Finset α, (⨅ S : Finset α, ∏ i ∈ S, (1 - g i)) ≤ ∏ i ∈ F, (1 - g i) :=
    fun F ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hg i).2⟩ F
  exact ⟨⟨le_ciInf fun _ ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hg i).2,
    by simpa using hle ∅⟩, hle⟩

private lemma tprod_one_sub_pos_iff_general {α : Type*} {g : α → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    0 < (∏' i, (1 - g i)) ↔ (∀ i, g i < 1) ∧ Summable g := by
  classical
  obtain ⟨⟨h0, _⟩, hle_F⟩ := tprod_one_sub_mem_Icc_and_le_prod hg
  refine ⟨fun hpos ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hlt1, hs⟩ ↦ ?_⟩
  · have hi := hpos.trans_le (hle_F {i}); rw [Finset.prod_singleton] at hi; linarith
  · by_contra hns
    have hex : ∃ F : Finset α, -Real.log (∏' i, (1 - g i)) + 1 ≤ ∑ i ∈ F, g i := by
      by_contra! hlt; exact hns (summable_of_sum_le (fun i ↦ (hg i).1) fun F ↦ (hlt F).le)
    obtain ⟨F, hF⟩ := hex
    have h1 := (hle_F F).trans (prod_one_sub_le_exp_neg_sum F fun i _ ↦ (hg i).2)
    have h2 : Real.exp (-∑ i ∈ F, g i) < ∏' i, (1 - g i) := by
      rw [← Real.exp_log hpos, Real.exp_lt_exp]; linarith
    linarith
  · have hne := tprod_one_add_ne_zero_of_summable (f := fun i ↦ -g i)
      (fun i ↦ by linarith [hlt1 i]) (by simpa [abs_of_nonneg (hg _).1] using hs)
    exact lt_of_le_of_ne h0 (by simpa only [sub_eq_add_neg] using hne.symm)

/-- Unconditional-product bounds $\prod_j (1 - \gamma_j) \in [0, 1]$ on $[d]$ and on
$[d] \setminus u$ for coordinate sequences in $[0, 1]$. -/
theorem hasProd_and_tprod_one_sub_coord {d : Dim} {γ_seq : Coord d → ℝ}
    (h01 : ∀ j, 0 ≤ γ_seq j ∧ γ_seq j ≤ 1) (u : Subset d) :
    (∏' j : Coord d, (1 - γ_seq j)) ∈ Set.Icc 0 1 ∧
      HasProd (fun j : {j : Coord d // j ∉ u} ↦ 1 - γ_seq j.1)
        (∏' j : {j : Coord d // j ∉ u}, (1 - γ_seq j.1)) ∧
      (0 ≤ ∏' j : {j : Coord d // j ∉ u}, (1 - γ_seq j.1) ∧
        (∏' j : {j : Coord d // j ∉ u}, (1 - γ_seq j.1)) ≤ 1) ∧
      (∀ F : Finset {j : Coord d // j ∉ u},
        (∏' j : {j : Coord d // j ∉ u}, (1 - γ_seq j.1)) ≤ ∏ j ∈ F, (1 - γ_seq j.1)) ∧
      (0 < (∏' j : Coord d, (1 - γ_seq j)) ↔ (∀ j, γ_seq j < 1) ∧ Summable γ_seq) :=
  ⟨(tprod_one_sub_mem_Icc_and_le_prod h01).1,
    (hasProd_ciInf_of_mem_Icc fun (j : {j : Coord d // j ∉ u}) ↦
      ⟨sub_nonneg.mpr (h01 j.1).2, sub_le_self _ (h01 j.1).1⟩).multipliable.hasProd,
    (tprod_one_sub_mem_Icc_and_le_prod fun (j : {j : Coord d // j ∉ u}) ↦ h01 j.1).1,
    (tprod_one_sub_mem_Icc_and_le_prod fun (j : {j : Coord d // j ∉ u}) ↦ h01 j.1).2,
    tprod_one_sub_pos_iff_general h01⟩

/-- Explicit infinite-product formula
$(T^\downarrow_{d,C} \gamma)_u = C^{-2|u|} \gamma_u \prod_{j \in [d] \setminus u} (1 - \gamma_j)$
for completely monotone product weights. -/
theorem invSumOp_prodWeight_eq {d : Dim} (C : ℝ) {γ_seq : Coord d → ℝ}
    (hcm : IsCompletelyMonotone (prodWeight γ_seq)) (u : Subset d) :
    invSumOp C (prodWeight γ_seq) u =
      (C ^ (2 * u.card))⁻¹ * prodWeight γ_seq u *
        ∏' j : {j : Coord d // j ∉ u}, (1 - γ_seq j.1) := by
  have h01 := isCompletelyMonotone_prodWeight_iff.mp hcm
  let g : {j : Coord d // j ∉ u} → ℝ := fun j ↦ 1 - γ_seq j.1
  have hg_prod : HasProd g (∏' j, g j) :=
    (hasProd_ciInf_of_mem_Icc fun (j : {j : Coord d // j ∉ u}) ↦
      ⟨sub_nonneg.mpr (h01 j.1).2, sub_le_self _ (h01 j.1).1⟩).multipliable.hasProd
  cases d with
  | fin n =>
    rw [invSumOp_fin, diffOp_prodWeight_of_disjoint γ_seq disjoint_sdiff_self_right, ← mul_assoc,
      tprod_fintype]
    exact congrArg _ <| Finset.prod_bij (fun x hx ↦ ⟨x, (Finset.mem_sdiff.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  | inf =>
    have htend : Filter.Tendsto (fun s : ℕ+ ↦ (prefixSet .inf (Coord.mkInf s) \ u).subtype (· ∉ u))
        Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun W ↦ by
      let F : Subset .inf := W.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨(maxIdx F).succPNat, fun s hs x hx ↦ Finset.mem_subtype.mpr
        (Finset.mem_sdiff.mpr ⟨?_, x.2⟩)⟩
      exact (subset_prefixSet_iff_maxIdx_le.mpr (by
        rw [Coord.val_mkInf]; exact (Nat.le_succ _).trans ((Nat.succPNat_coe _).symm.le.trans hs)))
        (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    have hprod_lim : Filter.Tendsto (fun s : ℕ+ ↦ ∏ j ∈ prefixSet .inf (Coord.mkInf s) \ u,
        (1 - γ_seq j)) Filter.atTop (nhds (∏' j, g j)) :=
      (hg_prod.comp htend).congr fun _ ↦ Finset.prod_bij (fun x _ ↦ x.1)
        (fun _ hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, Finset.mem_subtype.mpr hx, rfl⟩)
        (fun _ _ ↦ rfl)
    have hdiff_lim := (hprod_lim.const_mul (prodWeight γ_seq u)).congr fun s ↦
      (diffOp_prodWeight_of_disjoint γ_seq (u := u)
        (v := prefixSet .inf (Coord.mkInf s) \ u) disjoint_sdiff_self_right).symm
    rw [invSumOp_inf, tendsto_nhds_unique (tendsto_diffOp_sdiff_prefixSet hcm u u) hdiff_lim,
      mul_assoc]

/-- For $C > 0$ and completely monotone product weights in infinite dimension,
$T^\downarrow_{\infty,C} \gamma = 0 \iff \sum_{j=1}^\infty \gamma_j = \infty$. -/
theorem invSumOp_prodWeight_eq_zero_iff {C : ℝ} (hC : 0 < C) {γ_seq : Coord .inf → ℝ}
    (hcm : IsCompletelyMonotone (prodWeight γ_seq)) :
    invSumOp C (prodWeight γ_seq) = 0 ↔ ¬ Summable γ_seq := by
  have h01 := isCompletelyMonotone_prodWeight_iff.mp hcm
  refine ⟨fun hlo0 hs ↦ ?_, fun hns ↦ ?_⟩
  · have hfin : {j : Coord .inf | γ_seq j = 1}.Finite := by
      have hev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      exact (Filter.eventually_cofinite.mp hev).subset fun _ hj1 hjlt ↦ by
        rw [Set.mem_ofPred_eq] at hj1; linarith
    let u₁ : Subset .inf := hfin.toFinset
    have hu₁ : 0 < prodWeight γ_seq u₁ :=
      Finset.prod_pos fun _ hj ↦ by rw [hfin.mem_toFinset.mp hj]; exact zero_lt_one
    have ht : 0 < ∏' j : {j : Coord .inf // j ∉ u₁}, (1 - γ_seq j.1) :=
      (tprod_one_sub_pos_iff_general fun j ↦ h01 j.1).mpr
        ⟨fun j ↦ lt_of_le_of_ne (h01 j.1).2 fun h1 ↦ j.2 (hfin.mem_toFinset.mpr h1),
          hs.comp_injective Subtype.val_injective⟩
    have h0 := congrFun hlo0 u₁; rw [invSumOp_prodWeight_eq C hcm u₁, Pi.zero_apply] at h0
    exact (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hC.ne')) hu₁.ne') ht.ne') h0
  · ext u
    have hns_sub : ¬ Summable (fun j : {j : Coord .inf // j ∉ u} ↦ γ_seq j.1) := fun hs_sub ↦ by
      have hs_ind : Summable (fun j : Coord .inf ↦ if j ∉ u then γ_seq j else 0) :=
        (Subtype.val_injective.summable_iff fun j hj ↦ by
          simp [show j ∈ u from not_not.mp fun hnu ↦ hj ⟨⟨j, hnu⟩, rfl⟩]).mp
          (hs_sub.congr fun j ↦ by simp [j.2])
      have hs_u : Summable (fun j : Coord .inf ↦ if j ∈ u then γ_seq j else 0) :=
        (hasSum_sum_of_ne_finset_zero (s := u) fun _ hj ↦ by simp [hj]).summable
      exact hns ((hs_u.add hs_ind).congr fun j ↦ by by_cases hj : j ∈ u <;> simp [hj])
    have ht0 : (∏' j : {j : Coord .inf // j ∉ u}, (1 - γ_seq j.1)) = 0 :=
      le_antisymm (le_of_not_gt fun hpos ↦ hns_sub
        ((tprod_one_sub_pos_iff_general fun j ↦ h01 j.1).mp hpos).2)
        (tprod_one_sub_mem_Icc_and_le_prod fun j : {j : Coord .inf // j ∉ u} ↦ h01 j.1).1.1
    rw [invSumOp_prodWeight_eq C hcm u, ht0, mul_zero, Pi.zero_apply]

/-- For completely monotone product weights in infinite dimension,
$\gamma \in \mathcal{A}_\infty \iff \sum_{j=1}^\infty \gamma_j < \infty \iff
\gamma \in \mathcal{P}_\infty$. -/
theorem isSigmaContCM_prodWeight_iff_summable {γ_seq : Coord .inf → ℝ}
    (hcm : IsCompletelyMonotone (prodWeight γ_seq)) :
    (IsSigmaContCM (prodWeight γ_seq) ↔ Summable γ_seq) ∧
      (Summable γ_seq ↔ IsFiniteSumCM (prodWeight γ_seq)) := by
  have h01 := isCompletelyMonotone_prodWeight_iff.mp hcm
  have h1 : IsSigmaContCM (prodWeight γ_seq) → Summable γ_seq := fun hA ↦ by
    have hfix := (sumOp_invSumOp_eq_iff_inf zero_lt_one hcm).mpr hA
    have hlo_ne : invSumOp 1 (prodWeight γ_seq) ≠ 0 := fun hlo0 ↦ by
      rw [hlo0, sumOp_zero] at hfix; have h_emp := congrFun hfix.symm ∅; simp at h_emp
    exact not_not.mp fun hns ↦ hlo_ne ((invSumOp_prodWeight_eq_zero_iff zero_lt_one hcm).mpr hns)
  have h2 : Summable γ_seq → IsFiniteSumCM (prodWeight γ_seq) := fun hs ↦ isFiniteSumCM_iff.mpr
    ⟨hcm, (summable_finsetProd_of_summable_nonneg (fun j ↦ (h01 j).1) hs).congr
      fun u ↦ (prodWeight_apply γ_seq u).symm⟩
  have h3 : IsFiniteSumCM (prodWeight γ_seq) → IsSigmaContCM (prodWeight γ_seq) :=
    fun hP ↦ isFiniteSumCM_ssubset_isSigmaContCM.subset hP
  exact ⟨⟨h1, fun hs ↦ h3 (h2 hs)⟩, ⟨h2, fun hP ↦ h1 (h3 hP)⟩⟩

/-! ### Section 3.2: Summability -/

/-- Lower bound $\sum_{u \subseteq [j],\, j \in u} C^{2|u|} \gamma_u \ge C^2 \Gamma_1 \gamma_j$
for POD weights in infinite dimension. -/
theorem podWeight_prefix_sum_ge {C a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ}
    (hpod : IsPODWeightWith a C_a Γ γ_seq) (j : Coord .inf) :
    C ^ 2 * Γ 1 * γ_seq j ≤
      ∑ u ∈ (prefixSet .inf j).powerset with j ∈ u, C ^ (2 * u.card) * podWeight Γ γ_seq u := by
  have hmem : ({j} : Subset .inf) ∈ (prefixSet .inf j).powerset.filter (j ∈ ·) := by
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff, mem_prefixSet_iff]
    exact ⟨le_rfl, Finset.mem_singleton_self j⟩
  simpa [mul_assoc] using Finset.single_le_sum
    (f := fun u : Subset .inf ↦ C ^ (2 * u.card) * podWeight Γ γ_seq u)
    (fun u _ ↦ mul_nonneg (even_pow_nonneg C u.card) (hpod.isWeight.nonneg u)) hmem

private lemma finset_sum_rpow_le_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg hs0) hp0.le hp1).trans (add_le_add le_rfl (ih hs0))

private lemma finset_sum_rpow_ge_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {τ : ℝ} (hτ : 1 ≤ τ) :
    ∑ i ∈ s, f i ^ τ ≤ (∑ i ∈ s, f i) ^ τ := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have h0 : 0 ≤ ∑ i ∈ s, f i ^ τ := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) τ
  have hstep : (∑ i ∈ s, f i ^ τ) ^ (1 / τ) ≤ ∑ i ∈ s, f i :=
    (finset_sum_rpow_le_one s (fun i hi ↦ Real.rpow_nonneg (hf i hi) τ)
      (one_div_pos.mpr hτ_pos) (div_le_one_of_le₀ hτ hτ_pos.le)).trans_eq
      (Finset.sum_congr rfl fun i hi ↦ by
        rw [← Real.rpow_mul (hf i hi), mul_one_div_cancel hτ_pos.ne', Real.rpow_one])
  exact (show ∑ i ∈ s, f i ^ τ = ((∑ i ∈ s, f i ^ τ) ^ (1 / τ)) ^ τ by
    rw [← Real.rpow_mul h0, one_div_mul_cancel hτ_pos.ne', Real.rpow_one]).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hstep hτ_pos.le)

private lemma sum_filter_mem_eq_sum_erase {α : Type*} [DecidableEq α] (P Q : Finset (Finset α))
    (a : α) (hmap : ∀ w ∈ Q, insert a w ∈ P ∧ a ∉ w) (hinv : ∀ u ∈ P, a ∈ u → u.erase a ∈ Q)
    (f : Finset α → ℝ) : ∑ u ∈ P with a ∈ u, f u = ∑ w ∈ Q, f (insert a w) :=
  (Finset.sum_bij (fun w _ ↦ insert a w)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨(hmap w hw).1, Finset.mem_insert_self a w⟩)
    (fun _ hw₁ _ hw₂ h ↦ by
      rw [← Finset.erase_insert (hmap _ hw₁).2, h, Finset.erase_insert (hmap _ hw₂).2])
    (fun u hu ↦ ⟨u.erase a, hinv u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2,
      Finset.insert_erase (Finset.mem_filter.mp hu).2⟩) (fun _ _ ↦ rfl)).symm

private lemma sum_powersetCard_factorial_mul_prod_le {α : Type*} (s : Finset α)
    {x : α → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∀ k : ℕ, ∑ w ∈ s.powersetCard k, (k.factorial : ℝ) * (∏ i ∈ w, x i) ≤ (∑ i ∈ s, x i) ^ k
  | 0 => by simp
  | k + 1 => by
    classical
    have hid : ∑ u ∈ s.powersetCard (k + 1), ((k + 1).factorial : ℝ) * (∏ i ∈ u, x i) =
        ∑ a ∈ s, x a * ∑ w ∈ (s.erase a).powersetCard k, (k.factorial : ℝ) * (∏ i ∈ w, x i) := by
      have hinner : ∀ a ∈ s, x a * (∑ w ∈ (s.erase a).powersetCard k,
          (k.factorial : ℝ) * (∏ i ∈ w, x i)) =
          ∑ u ∈ s.powersetCard (k + 1) with a ∈ u, (k.factorial : ℝ) * (∏ i ∈ u, x i) := by
        intro a ha
        rw [Finset.mul_sum, sum_filter_mem_eq_sum_erase (s.powersetCard (k + 1))
          ((s.erase a).powersetCard k) a (fun w hw ↦ by
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hw
            have hna : a ∉ w := fun m ↦ Finset.notMem_erase a s (hsub m)
            exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
              ⟨ha, hsub.trans (Finset.erase_subset a s)⟩,
              by rw [Finset.card_insert_of_notMem hna, hcard]⟩, hna⟩)
          (fun u hu hau ↦ by
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
            exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hsub,
              by rw [Finset.card_erase_of_mem hau, hcard, Nat.add_sub_cancel]⟩)]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [Finset.prod_insert (fun m ↦ Finset.notMem_erase a s
          ((Finset.mem_powersetCard.mp hw).1 m))]; ring
      rw [Finset.sum_congr rfl hinner]; simp only [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
        hcard, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    rw [hid]
    refine (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (hx a ha)).trans_eq
      (by rw [← Finset.sum_mul, pow_succ'])
    exact (sum_powersetCard_factorial_mul_prod_le (s.erase a)
      (fun i hi ↦ hx i (Finset.mem_of_mem_erase hi)) k).trans (pow_le_pow_left₀
        (Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_of_mem_erase hi))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a s) fun i hi _ ↦ hx i hi) k)

private lemma prefix_filter_mem_factorial_sum_le {x : Coord .inf → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsx : Summable x) (hTx : (∑' i, x i) < 1) (j : Coord .inf) :
    ∑ u ∈ (prefixSet .inf j).powerset with j ∈ u, (u.card.factorial : ℝ) * (∏ i ∈ u, x i) ≤
      x j / (1 - ∑' i, x i) ^ 2 := by
  set S := (prefixSet .inf j).erase j; set T := ∑' i, x i
  have hT0 : 0 ≤ T := tsum_nonneg hx
  have hbij : ∑ u ∈ (prefixSet .inf j).powerset with j ∈ u,
        (u.card.factorial : ℝ) * (∏ i ∈ u, x i) =
      x j * ∑ w ∈ S.powerset,
        ((w.card + 1 : ℕ) : ℝ) * ((w.card.factorial : ℝ) * ∏ i ∈ w, x i) := by
    rw [Finset.mul_sum, sum_filter_mem_eq_sum_erase (prefixSet .inf j).powerset S.powerset j
      (fun w hw ↦ ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨mem_prefixSet_iff.mpr le_rfl,
          (Finset.mem_powerset.mp hw).trans (Finset.erase_subset _ _)⟩),
        fun m ↦ Finset.notMem_erase j _ (Finset.mem_powerset.mp hw m)⟩)
      (fun u hu _ ↦ Finset.mem_powerset.mpr (Finset.erase_subset_erase j
        (Finset.mem_powerset.mp hu)))]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hnj : j ∉ w := fun m ↦ Finset.notMem_erase j _ (Finset.mem_powerset.mp hw m)
    rw [Finset.card_insert_of_notMem hnj, Nat.factorial_succ, Nat.cast_mul, Finset.prod_insert hnj]
    ring
  have hfib : ∑ w ∈ S.powerset, ((w.card + 1 : ℕ) : ℝ) * ((w.card.factorial : ℝ) * ∏ i ∈ w, x i) =
      ∑ k ∈ Finset.range (S.card + 1), ((k + 1 : ℕ) : ℝ) *
        ∑ w ∈ S.powersetCard k, (k.factorial : ℝ) * ∏ i ∈ w, x i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1))
      fun w hw ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
        (Finset.mem_powerset.mp hw)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.powersetCard_eq_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  have hgeom : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * T ^ k) (1 / (1 - T) ^ 2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hT0])
  have hsum_le := (Finset.sum_le_sum (s := Finset.range (S.card + 1)) fun k _ ↦
    mul_le_mul_of_nonneg_left ((sum_powersetCard_factorial_mul_prod_le S (fun i _ ↦ hx i) k).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hx i)
        (hsx.sum_le_tsum S fun i _ ↦ hx i) k)) (by positivity)).trans
    ((hgeom.summable.sum_le_tsum _ fun k _ ↦
      mul_nonneg (by positivity) (pow_nonneg hT0 k)).trans_eq hgeom.tsum_eq)
  rw [hbij, hfib]
  exact (mul_le_mul_of_nonneg_left hsum_le (hx j)).trans_eq (mul_one_div (x j) ((1 - T) ^ 2))

private lemma factorial_rpow_mul_pow_le_exp (k : ℕ) {x α : ℝ} (hx : 0 < x)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (k.factorial : ℝ) ^ α * x ^ k ≤ Real.exp (x ^ (1 / (1 - α))) * (k.factorial : ℝ) := by
  set β := 1 - α; set y := x ^ (1 / β)
  have hβ0 : 0 < β := sub_pos.mpr hα1
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx _
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hyk : (y ^ k) ^ β = x ^ k := by
    rw [← Real.rpow_natCast y, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast x]; dsimp [y]
    rw [← Real.rpow_mul hx.le, show (1 / β) * ((k : ℝ) * β) = (k : ℝ) by field_simp]
  have hx_le : x ^ k ≤ Real.exp y * (k.factorial : ℝ) ^ β := by
    calc x ^ k = (y ^ k) ^ β := hyk.symm
      _ ≤ (Real.exp y * (k.factorial : ℝ)) ^ β := Real.rpow_le_rpow (pow_nonneg hy0.le k)
          ((div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp y hy0.le k)) hβ0.le
      _ = (Real.exp y) ^ β * (k.factorial : ℝ) ^ β := Real.mul_rpow (Real.exp_nonneg y) hfac_pos.le
      _ ≤ Real.exp y * (k.factorial : ℝ) ^ β := mul_le_mul_of_nonneg_right
          (by simpa using Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hy0.le) hβ1)
          (Real.rpow_nonneg hfac_pos.le β)
  exact (mul_le_mul_of_nonneg_left hx_le (Real.rpow_nonneg hfac_pos.le α)).trans_eq <| by
    rw [show (k.factorial : ℝ) ^ α * (Real.exp y * (k.factorial : ℝ) ^ β) =
      Real.exp y * ((k.factorial : ℝ) ^ α * (k.factorial : ℝ) ^ β) by ring,
      ← Real.rpow_add hfac_pos, show α + β = 1 by dsimp [β]; ring, Real.rpow_one]

private lemma podWeight_prefix_sum_le_of_tau {C a C_a τ : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hτ1 : 1 ≤ τ) (haτ : a ≤ τ)
    (hs : Summable (fun i : Coord .inf ↦ (C ^ 2 * γ_seq i) ^ (1 / τ)))
    (hT : (∑' i : Coord .inf, (C ^ 2 * γ_seq i) ^ (1 / τ)) < 1) :
    ∃ c > 0, ∀ j : Coord .inf,
      (∑ u ∈ (prefixSet .inf j).powerset with j ∈ u, C ^ (2 * u.card) * podWeight Γ γ_seq u) ≤
        c * γ_seq j := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
  let x : Coord .inf → ℝ := fun i ↦ (C ^ 2 * γ_seq i) ^ (1 / τ)
  have hx : ∀ i, 0 ≤ x i := fun i ↦
    Real.rpow_nonneg (mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg i)) _
  set T := ∑' i, x i; have h1T_pos : 0 < (1 - T) ^ 2 := sq_pos_of_pos (sub_pos.mpr hT)
  let c : ℝ := C_a * C ^ 2 / ((1 - T) ^ 2) ^ τ
  refine ⟨c, div_pos (mul_pos hpod.C_a_pos (sq_pos_of_pos hC)) (Real.rpow_pos_of_pos h1T_pos τ),
    fun j ↦ ?_⟩
  let P := (prefixSet .inf j).powerset.filter (j ∈ ·)
  have hterm : ∀ u ∈ P, C ^ (2 * u.card) * podWeight Γ γ_seq u ≤
      C_a * ((u.card.factorial : ℝ) * ∏ i ∈ u, x i) ^ τ := fun u _ ↦ by
    have hfac1 : (1 : ℝ) ≤ (u.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u.card
    have hprod_eq : C ^ (2 * u.card) * (∏ i ∈ u, γ_seq i) = (∏ i ∈ u, x i) ^ τ := by
      rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib,
        finset_prod_rpow_nonneg u (fun i _ ↦ hx i) τ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [x]; rw [← Real.rpow_mul (mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg i)),
        one_div_mul_cancel hτ_pos.ne', Real.rpow_one]
    have hpx0 : 0 ≤ (∏ i ∈ u, x i) ^ τ :=
      Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hx i) τ
    calc C ^ (2 * u.card) * podWeight Γ γ_seq u
        = Γ u.card * (∏ i ∈ u, x i) ^ τ := by rw [podWeight_apply, ← hprod_eq]; ring
      _ ≤ (C_a * (u.card.factorial : ℝ) ^ τ) * (∏ i ∈ u, x i) ^ τ := mul_le_mul_of_nonneg_right
          ((hpod.Gamma_le trivial).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hfac1 haτ) hpod.C_a_pos.le)) hpx0
      _ = C_a * ((u.card.factorial : ℝ) * ∏ i ∈ u, x i) ^ τ := by
          rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ hx i)]
  have hP0 : ∀ u ∈ P, 0 ≤ (u.card.factorial : ℝ) * ∏ i ∈ u, x i :=
    fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ hx i)
  calc ∑ u ∈ P, C ^ (2 * u.card) * podWeight Γ γ_seq u
      ≤ C_a * (∑ u ∈ P, (u.card.factorial : ℝ) * ∏ i ∈ u, x i) ^ τ := by
        refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (finset_sum_rpow_ge_one P hP0 hτ1) hpod.C_a_pos.le
    _ ≤ C_a * (x j / (1 - T) ^ 2) ^ τ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg hP0)
          (prefix_filter_mem_factorial_sum_le hx hs hT j) hτ_pos.le) hpod.C_a_pos.le
    _ = c * γ_seq j := by
        rw [Real.div_rpow (hx j) h1T_pos.le]; dsimp [x, c]
        rw [← Real.rpow_mul (mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg j)),
          one_div_mul_cancel hτ_pos.ne', Real.rpow_one]; ring

/-- Upper bound $\sum_{u \subseteq [j],\, j \in u} C^{2|u|} \gamma_u \le c \gamma_j$ for POD
weights in infinite dimension under either $p > a$ with $\sum_j \gamma_j < \infty$ or $p = a \ge 1$
with $\sum_j (C^2 \gamma_j)^{1/a} < 1$. -/
theorem podWeight_prefix_sum_le {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hcond : (ENNReal.ofReal a < weightDecay γ_seq ∧ Summable γ_seq) ∨
      (weightDecay γ_seq = ENNReal.ofReal a ∧ 1 ≤ a ∧
        Summable (fun i : Coord .inf ↦ (C ^ 2 * γ_seq i) ^ (1 / a)) ∧
        (∑' i : Coord .inf, (C ^ 2 * γ_seq i) ^ (1 / a)) < 1)) :
    ∃ c > 0, ∀ j : Coord .inf,
      (∑ u ∈ (prefixSet .inf j).powerset with j ∈ u, C ^ (2 * u.card) * podWeight Γ γ_seq u) ≤
        c * γ_seq j := by
  rcases hcond with ⟨hp_gt, hsum⟩ | ⟨_, ha1, hs_a, hT_a⟩
  · rcases eq_or_lt_of_le (hpod.gamma_nonneg ⊥) with hbot0 | hbot_pos
    · refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
      have hj0 : γ_seq j = 0 :=
        le_antisymm ((hpod.gamma_antitone bot_le).trans hbot0.symm.le) (hpod.gamma_nonneg j)
      rw [Finset.sum_eq_zero fun u hu ↦ by
        rw [podWeight_apply, Finset.prod_eq_zero (Finset.mem_filter.mp hu).2 hj0, mul_zero,
          mul_zero], hj0, mul_zero]
    · have hex_tau : ∃ τ : ℝ, 1 ≤ τ ∧ a < τ ∧
          Summable (fun i : Coord .inf ↦ (C ^ 2 * γ_seq i) ^ (1 / τ)) := by
        by_cases ha1 : a < 1
        · exact ⟨1, le_rfl, ha1, by simpa using hsum.mul_left (C ^ 2)⟩
        · push Not at ha1; obtain ⟨q, hqa, hqp⟩ := exists_between hp_gt
          have hq0 : 0 < q := (ENNReal.ofReal_pos.mpr hpod.a_pos).trans hqa
          let τ := q.toReal
          have ha_lt_τ : a < τ := by
            rw [← ENNReal.ofReal_toReal hqp.ne_top] at hqa
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hq0.ne' hqp.ne_top)).mp hqa
          exact ⟨τ, ha1.trans ha_lt_τ.le, ha_lt_τ,
            ((summable_of_lt_weightDecay hpod.gamma_nonneg hq0 hqp).mul_left
              ((C ^ 2) ^ (1 / τ))).congr fun i ↦
                (Real.mul_rpow (sq_nonneg C) (hpod.gamma_nonneg i) (z := 1 / τ)).symm⟩
      obtain ⟨τ, hτ1, ha_lt_τ, hs_τ⟩ := hex_tau
      have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
      set S_τ := ∑' i : Coord .inf, (C ^ 2 * γ_seq i) ^ (1 / τ)
      have hS_pos : 0 < S_τ := hs_τ.tsum_pos
        (fun i ↦ Real.rpow_nonneg (mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg i)) _) ⊥
        (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hC) hbot_pos) _)
      set R := (2 * S_τ) ^ τ; have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) τ
      set C_tilde := C / Real.sqrt R
      have hCt_pos : 0 < C_tilde := div_pos hC (Real.sqrt_pos.mpr hR_pos)
      have hCt_sq : C_tilde ^ 2 = C ^ 2 / R := by
        dsimp [C_tilde]; rw [div_pow, Real.sq_sqrt hR_pos.le]
      let x_t : Coord .inf → ℝ := fun i ↦ (C_tilde ^ 2 * γ_seq i) ^ (1 / τ)
      have hxt_eq : ∀ i, x_t i = (2 * S_τ)⁻¹ * (C ^ 2 * γ_seq i) ^ (1 / τ) := fun i ↦ by
        dsimp [x_t]; rw [hCt_sq, div_mul_eq_mul_div,
          Real.div_rpow (mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg i)) hR_pos.le,
          show R ^ (1 / τ) = 2 * S_τ by
            dsimp [R]; rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hτ_pos.ne',
              Real.rpow_one], div_eq_inv_mul]
      have hs_xt : Summable x_t := (hs_τ.mul_left (2 * S_τ)⁻¹).congr fun i ↦ (hxt_eq i).symm
      have hTxt_lt : (∑' i, x_t i) < 1 := by
        rw [tsum_congr hxt_eq, tsum_mul_left, show (2 * S_τ)⁻¹ * S_τ = 1 / 2 by
          field_simp [hS_pos.ne']]; norm_num
      set M := Real.exp ((2 * S_τ) ^ (1 / (1 - a / τ))); have hM_pos : 0 < M := Real.exp_pos _
      let Γ' : ℕ → ℝ := fun k ↦ Γ k * R ^ k
      have hpod' : IsPODWeightWith τ (C_a * M ^ τ) Γ' γ_seq := by
        refine isPODWeightWith_iff.mpr ⟨hτ_pos,
          mul_pos hpod.C_a_pos (Real.rpow_pos_of_pos hM_pos τ),
          fun k _ ↦ mul_nonneg (hpod.Gamma_nonneg trivial) (pow_nonneg hR_pos.le k),
          fun k _ ↦ ?_, hpod.gamma_nonneg, hpod.gamma_antitone⟩
        have h2S : 0 ≤ 2 * S_τ := by positivity
        have hfac_R : (k.factorial : ℝ) ^ a * R ^ k ≤ (M * (k.factorial : ℝ)) ^ τ := by
          rw [show (k.factorial : ℝ) ^ a * R ^ k =
              ((k.factorial : ℝ) ^ (a / τ) * (2 * S_τ) ^ k) ^ τ by
            rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg h2S _),
              ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ a hτ_pos.ne']; dsimp [R]
            rw [← Real.rpow_natCast ((2 * S_τ) ^ τ), ← Real.rpow_mul h2S,
              ← Real.rpow_natCast (2 * S_τ), ← Real.rpow_mul h2S, mul_comm τ]]
          exact Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg h2S _))
            (factorial_rpow_mul_pow_le_exp k (by positivity) (div_pos hpod.a_pos hτ_pos)
              ((div_lt_one hτ_pos).mpr ha_lt_τ)) hτ_pos.le
        calc Γ k * R ^ k ≤ (C_a * (k.factorial : ℝ) ^ a) * R ^ k :=
              mul_le_mul_of_nonneg_right (hpod.Gamma_le trivial) (pow_nonneg hR_pos.le k)
          _ ≤ C_a * (M * (k.factorial : ℝ)) ^ τ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfac_R hpod.C_a_pos.le
          _ = (C_a * M ^ τ) * (k.factorial : ℝ) ^ τ := by
              rw [Real.mul_rpow hM_pos.le (Nat.cast_nonneg _), mul_assoc]
      obtain ⟨c, hc_pos, hbound⟩ :=
        podWeight_prefix_sum_le_of_tau hCt_pos hpod' hτ1 le_rfl hs_xt hTxt_lt
      refine ⟨c, hc_pos, fun j ↦ (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_)).trans (hbound j)⟩
      rw [podWeight_apply, podWeight_apply, pow_mul, pow_mul,
        show C ^ 2 = R * C_tilde ^ 2 by rw [hCt_sq, mul_div_cancel₀ _ hR_pos.ne'], mul_pow]
      dsimp [Γ']; ring
  · exact podWeight_prefix_sum_le_of_tau hC hpod ha1 le_rfl hs_a hT_a

/-- Infinite-product evaluation
$\sum_{u \in \mathcal{U}_d} C^{2|u|} \prod_{j \in u} \gamma_j =
\prod_{j \in [d]} (1 + C^2 \gamma_j)$ for summable nonnegative coordinate sequences. -/
theorem tsum_pow_card_mul_prodWeight {d : Dim} (C : ℝ) {γ_seq : Coord d → ℝ}
    (hγ : ∀ j, 0 ≤ γ_seq j) (hs : Summable γ_seq) :
    IsSummableWeight C (prodWeight γ_seq) ∧
      (∑' u : Subset d, C ^ (2 * u.card) * prodWeight γ_seq u) =
        ∏' j : Coord d, (1 + C ^ 2 * γ_seq j) := by
  have hcongr : (fun u : Subset d ↦ C ^ (2 * u.card) * prodWeight γ_seq u) =
      fun u : Subset d ↦ ∏ j ∈ u, (C ^ 2 * γ_seq j) := by
    ext u; rw [pow_mul, pow_card_mul_prodWeight, prodWeight_apply]
  have hs_prod := summable_finsetProd_of_summable_nonneg
    (fun j ↦ mul_nonneg (sq_nonneg C) (hγ j)) (hs.mul_left (C ^ 2))
  exact ⟨isSummableWeight_iff.mpr ⟨prodWeight_isWeight hγ, hcongr ▸ hs_prod⟩,
    by rw [hcongr, ← tprod_one_add hs_prod]⟩

/-- For product weights in infinite dimension and $C > 0$,
$\gamma \in \mathcal{S}_{\infty,C} \iff \sum_{j \in \mathbb{N}} \gamma_j < \infty$. -/
theorem isSummableWeight_prodWeight_iff {C : ℝ} (hC : 0 < C) {γ_seq : Coord .inf → ℝ}
    (hγ : ∀ j, 0 ≤ γ_seq j) :
    IsSummableWeight C (prodWeight γ_seq) ↔ Summable γ_seq := by
  refine ⟨fun hS ↦ ?_, fun hs ↦ (tsum_pow_card_mul_prodWeight C hγ hs).1⟩
  exact (((hS.summable.comp_injective Finset.singleton_injective).congr fun j ↦
    show _ = C ^ 2 * γ_seq j by simp).mul_left (C ^ 2)⁻¹).congr fun j ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hC.ne'), one_mul]

private lemma isSummableWeight_podWeight_of_prefix_bound {C a C_a c : ℝ}
    {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hc0 : 0 ≤ c) (hs_γ : Summable γ_seq)
    (hbound : ∀ j : Coord .inf,
      (∑ u ∈ (prefixSet .inf j).powerset with j ∈ u, C ^ (2 * u.card) * podWeight Γ γ_seq u) ≤
        c * γ_seq j) : IsSummableWeight C (podWeight Γ γ_seq) := by
  let f : Subset .inf → ℝ := fun u ↦ C ^ (2 * u.card) * podWeight Γ γ_seq u
  have hf0 : ∀ u, 0 ≤ f u := fun u ↦ mul_nonneg (even_pow_nonneg C u.card) (hpod.isWeight.nonneg u)
  refine isSummableWeight_iff.mpr ⟨hpod.isWeight,
    summable_of_sum_le (c := f ∅ + c * ∑' j, γ_seq j) hf0 fun F ↦ ?_⟩
  let r : ℕ+ := (F.sup maxIdx).succPNat; let S_r : Subset .inf := prefixSet .inf (Coord.mkInf r)
  let t : Coord .inf → Finset (Subset .inf) := fun j ↦ (prefixSet .inf j).powerset.filter (j ∈ ·)
  have hF_sub : F ⊆ S_r.powerset := fun u hu ↦ by
    rw [Finset.mem_powerset, subset_prefixSet_iff_maxIdx_le, Coord.val_mkInf]
    exact (Finset.le_sup (f := maxIdx) hu).trans (by simp [r, Nat.succPNat_coe])
  have herase : S_r.powerset.erase ∅ = S_r.biUnion t := by
    ext u; simp only [t, Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_filter]
    refine ⟨fun ⟨hne_emp, hu_sub⟩ ↦ ?_, fun ⟨j, hjS, huj, hju⟩ ↦
      ⟨Finset.nonempty_iff_ne_empty.mp ⟨j, hju⟩,
        huj.trans (prefixSet_mono (mem_prefixSet_iff.mp hjS))⟩⟩
    have hne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
    obtain ⟨j, hju, hj_sup⟩ := u.exists_mem_eq_sup' hne (fun i ↦ (i.1 : ℕ))
    have hj_eq : (j.1 : ℕ) = maxIdx u := by rw [maxIdx_def, ← Finset.sup'_eq_sup hne, hj_sup]
    exact ⟨j, hu_sub hju, ⟨subset_prefixSet_iff_maxIdx_le.mpr hj_eq.symm.le, hju⟩⟩
  have hdisj : (S_r : Set (Coord .inf)).PairwiseDisjoint t := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <| Subtype.ext <| PNat.coe_injective <| by
      obtain ⟨h1a, h1b⟩ := Finset.mem_filter.mp hu₁; obtain ⟨h2a, h2b⟩ := Finset.mem_filter.mp hu₂
      exact (le_antisymm (le_maxIdx_of_mem h1b)
        (subset_prefixSet_iff_maxIdx_le.mp (Finset.mem_powerset.mp h1a))).trans
        (le_antisymm (le_maxIdx_of_mem h2b)
          (subset_prefixSet_iff_maxIdx_le.mp (Finset.mem_powerset.mp h2a))).symm
  calc ∑ u ∈ F, f u ≤ ∑ u ∈ S_r.powerset, f u :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun u _ _ ↦ hf0 u
    _ = f ∅ + ∑ j ∈ S_r, ∑ u ∈ t j, f u := by
        rw [← Finset.add_sum_erase S_r.powerset f (Finset.mem_powerset.mpr
          (Finset.empty_subset _)), herase, Finset.sum_biUnion hdisj]
    _ ≤ f ∅ + c * ∑ j ∈ S_r, γ_seq j := by
        rw [Finset.mul_sum]; exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hbound j)
    _ ≤ f ∅ + c * ∑' j, γ_seq j := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs_γ.sum_le_tsum S_r fun j _ ↦ hpod.gamma_nonneg j) hc0)

/-- Subcritical summability equivalence for POD weights ($p > a$ and $\Gamma_1 > 0$):
$\gamma \in \mathcal{S}_{\infty,C} \iff \sum_{j \in \mathbb{N}} \gamma_j < \infty$. -/
theorem isSummableWeight_podWeight_iff_of_lt_decay {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hp : ENNReal.ofReal a < weightDecay γ_seq) (hΓ1 : 0 < Γ 1) :
    IsSummableWeight C (podWeight Γ γ_seq) ↔ Summable γ_seq := by
  refine ⟨fun hS ↦ ?_, fun hs ↦ ?_⟩
  · have hc_ne : C ^ 2 * Γ 1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC.ne') hΓ1.ne'
    exact (((hS.summable.comp_injective Finset.singleton_injective).congr fun j ↦
      show _ = (C ^ 2 * Γ 1) * γ_seq j by simp [mul_assoc]).mul_left (C ^ 2 * Γ 1)⁻¹).congr
      fun j ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  · obtain ⟨c, hc_pos, hbound⟩ := podWeight_prefix_sum_le hC hpod (Or.inl ⟨hp, hs⟩)
    exact isSummableWeight_podWeight_of_prefix_bound hpod hc_pos.le hs hbound

/-- Critical summability criterion for POD weights ($p = a \ge 1$):
$\sum_{j \in \mathbb{N}} (C^2 \gamma_j)^{1/a} < 1$ implies $\gamma \in \mathcal{S}_{\infty,C}$. -/
theorem isSummableWeight_podWeight_of_eq_decay {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hp : weightDecay γ_seq = ENNReal.ofReal a) (ha1 : 1 ≤ a)
    (hs : Summable (fun j : Coord .inf ↦ (C ^ 2 * γ_seq j) ^ (1 / a)))
    (hT : (∑' j : Coord .inf, (C ^ 2 * γ_seq j) ^ (1 / a)) < 1) :
    IsSummableWeight C (podWeight Γ γ_seq) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hs_Cγ : Summable (fun j : Coord .inf ↦ C ^ 2 * γ_seq j) := by
    refine Summable.of_norm_bounded_eventually hs ?_
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with j hj
    have hj0 : 0 ≤ C ^ 2 * γ_seq j := mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg j)
    rw [Real.norm_of_nonneg hj0]
    rcases eq_or_lt_of_le hj0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (one_div_pos.mpr ha_pos).ne']
    · have hle1 : C ^ 2 * γ_seq j ≤ 1 := by
        by_contra hgt
        exact hj.not_ge (Real.one_le_rpow (lt_of_not_ge hgt).le (one_div_pos.mpr ha_pos).le)
      simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 (div_le_one_of_le₀ ha1 ha_pos.le)
  have hs_γ : Summable γ_seq := (hs_Cγ.mul_left (C ^ 2)⁻¹).congr fun j ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hC.ne'), one_mul]
  obtain ⟨c, hc_pos, hbound⟩ := podWeight_prefix_sum_le hC hpod (Or.inr ⟨hp, ha1, hs, hT⟩)
  exact isSummableWeight_podWeight_of_prefix_bound hpod hc_pos.le hs_γ hbound

private lemma finiteOrder_term_bounds {d : Dim} {C : ℝ} (hC : 0 < C) {ω : ℕ}
    {γ : Subset d → ℝ} (hfo : IsFiniteOrderWeight ω γ) (u : Subset d) :
    min 1 (C ^ (2 * ω)) * γ u ≤ C ^ (2 * u.card) * γ u ∧
      C ^ (2 * u.card) * γ u ≤ max 1 (C ^ (2 * ω)) * γ u := by
  by_cases hcard : u.card ≤ ω
  · have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
    have hpow :
        min 1 (C ^ (2 * ω)) ≤ C ^ (2 * u.card) ∧ C ^ (2 * u.card) ≤ max 1 (C ^ (2 * ω)) := by
      rw [pow_mul, pow_mul]; rcases le_or_gt (C ^ 2) 1 with hle1 | hgt1
      · exact ⟨(min_le_right _ _).trans (pow_le_pow_of_le_one hC2.le hle1 hcard),
          (pow_le_one₀ hC2.le hle1).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans (one_le_pow₀ hgt1.le),
          (pow_le_pow_right₀ hgt1.le hcard).trans (le_max_right _ _)⟩
    exact ⟨mul_le_mul_of_nonneg_right hpow.1 (hfo.isWeight u),
      mul_le_mul_of_nonneg_right hpow.2 (hfo.isWeight u)⟩
  · rw [hfo.eq_zero_of_lt_card (lt_of_not_ge hcard)]; simp

/-- For finite-order weights of order $\omega \in \mathbb{N}$ and $C > 0$,
$\gamma \in \mathcal{S}_{d,C} \iff \sum_{u \in \mathcal{U}_d} \gamma_u < \infty$. -/
theorem isSummableWeight_of_isFiniteOrderWeight_iff {d : Dim} {C : ℝ} (hC : 0 < C) {ω : ℕ}
    {γ : Subset d → ℝ} (hfo : IsFiniteOrderWeight ω γ) :
    IsSummableWeight C γ ↔ Summable γ := by
  refine ⟨fun hS ↦ ?_, fun hs ↦ isSummableWeight_iff.mpr ⟨hfo.isWeight, ?_⟩⟩
  · have hmin : 0 < min 1 (C ^ (2 * ω)) := lt_min zero_lt_one (pow_pos hC _)
    exact ((Summable.of_nonneg_of_le (fun u ↦ mul_nonneg hmin.le (hfo.isWeight u))
      (fun u ↦ (finiteOrder_term_bounds hC hfo u).1) hS.summable).mul_left
      (min 1 (C ^ (2 * ω)))⁻¹).congr fun _ ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hmin.ne', one_mul]
  · exact Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (even_pow_nonneg C u.card) (hfo.isWeight u))
      (fun u ↦ (finiteOrder_term_bounds hC hfo u).2) (hs.mul_left (max 1 (C ^ (2 * ω))))

end Papers.arxiv_2604_27160
