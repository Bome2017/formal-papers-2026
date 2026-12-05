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

public import Papers.arxiv_2604_27160.ParticularWeights

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Invariance Properties and Bounds for Particular Classes of Weights

Formalization of Section 3.3 of Michael Gnewuch, Peter Kritzer, and Klaus Ritter,
*Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`),
studying invariance properties and two-sided bounds for finite-order, product, and POD weights
under the summation operator $T^\uparrow_{d,C}$ and its inverse $T^\downarrow_{d,C}$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2604_27160.IsFiniteOrderWeight.sumOp`,
  `Papers.arxiv_2604_27160.IsFiniteOrderWeight.invSumOp`: invariance of finite-order weights of
  order $\omega$ under $T^\uparrow_{d,C}$ and $T^\downarrow_{d,C}$.
* `Papers.arxiv_2604_27160.sumOp_prodWeight_eq`,
  `Papers.arxiv_2604_27160.isProductWeight_sumOp_prodWeight_iff`,
  `Papers.arxiv_2604_27160.isPODWeight_sumOp_prodWeight`,
  `Papers.arxiv_2604_27160.not_isPODWeight_sumOp_fin3_counterexample`,
  `Papers.arxiv_2604_27160.not_isPODWeight_invSumOp_prodWeight_counterexample`: explicit
  product-weight formulas and counterexamples to POD invariance under $T^\uparrow$ and
  $T^\downarrow$.
* `Papers.arxiv_2604_27160.prodWeight_sumOp_bounds`,
  `Papers.arxiv_2604_27160.prodWeight_invSumOp_bounds`,
  `Papers.arxiv_2604_27160.tprod_one_sub_pos_iff`: two-sided product-weight bounds and
  positivity characterization for $c' = \prod_{j \in [d]} (1 - \gamma_j)$.
* `Papers.arxiv_2604_27160.podSumOpUpperWeight`,
  `Papers.arxiv_2604_27160.podSumOpUpperConst`,
  `Papers.arxiv_2604_27160.podWeight_sumOp_bounds`,
  `Papers.arxiv_2604_27160.podWeight_invSumOp_bounds`,
  `Papers.arxiv_2604_27160.podSumOpUpperWeight_erratum_counterexample`,
  `Papers.arxiv_2604_27160.rem6_literal_invSumOp_eq_zero_and_not_cm`,
  `Papers.arxiv_2604_27160.rem6_repaired_pod_invSumOp_eq_zero`,
  `Papers.arxiv_2604_27160.podSumOpUpperConst_lt_top_iff`: two-sided POD-weight bounds,
  statement-discrepancy counterexamples and repaired sharpness witness, and characterization of
  $c < \infty$.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`, lines
1679–2017): Remark `\label{r3}` (`IsFiniteOrderWeight.sumOp`, `IsFiniteOrderWeight.invSumOp`),
Remark `\label{r2}` (`sumOp_prodWeight_eq`, `isProductWeight_sumOp_prodWeight_iff`,
`isPODWeight_sumOp_prodWeight`, `not_isPODWeight_sumOp_fin3_counterexample`,
`not_isPODWeight_invSumOp_prodWeight_counterexample`), Proposition `\label{l6}`
(`prodWeight_sumOp_bounds`, `prodWeight_invSumOp_bounds`), Remark `\label{Rem5}`
(`tprod_one_sub_pos_iff`), Proposition `\label{l7}` (`podSumOpUpperWeight`,
`podSumOpUpperConst`, `podWeight_sumOp_bounds`, `podWeight_invSumOp_bounds`), Remark
`\label{Rem6}` (`rem6_literal_invSumOp_eq_zero_and_not_cm`,
`rem6_repaired_pod_invSumOp_eq_zero`), and the unlabelled $c < \infty$ remark on lines 2006–2016
(`podSumOpUpperConst_lt_top_iff`).

## Formalization Notes

1. Proposition `\ref{l7}` (line 1912): the secondary expression $C_a (2^{|u|} |u|!)^a \eta_u$
   retains $\Gamma_{|u|}$ from $\eta_u$, disagreeing with the primary definition
   $\xi_u := C_a (|u|!)^a \prod_{j \in u} (2^a C^2 \gamma_j)$ on lines 1909–1911 and violating
   $T^\uparrow_{d,C} \gamma \le c \cdot \xi$ (`podSumOpUpperWeight_erratum_counterexample`).
2. Remark `\ref{Rem6}` (lines 1990–2000): $\gamma_1 = 1, \gamma_2 = 1/2, \Gamma_1 = 1/2,
   \Gamma_2 = 1$ gives $\gamma_{\{2\}} < \gamma_{\{1,2\}}$
   (`rem6_literal_invSumOp_eq_zero_and_not_cm`), repaired by $\gamma_1 = \gamma_2 = 1/2,
   \Gamma_0 = 1, \Gamma_1 = 1/2, \Gamma_2 = 1$ (`rem6_repaired_pod_invSumOp_eq_zero`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2604_27160

/-! ### Section 3.3: Invariance Properties -/

private lemma even_pow_nonneg (C : ℝ) (k : ℕ) : 0 ≤ C ^ (2 * k) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg C) k

private lemma prod_mem_Icc_zero_one {α : Type*} (F : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ F, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ (∏ i ∈ F, f i) ∧ (∏ i ∈ F, f i) ≤ 1 :=
  Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩)
    ⟨zero_le_one, le_rfl⟩ hf

/-- The summation operator `sumOp C` preserves finite-order weights of order $\omega$. -/
theorem IsFiniteOrderWeight.sumOp {d : Dim} {ω : ℕ} {C : ℝ} {γ : Subset d → ℝ}
    (hfo : IsFiniteOrderWeight ω γ) : IsFiniteOrderWeight ω (sumOp C γ) := by
  refine isFiniteOrderWeight_iff.mpr ⟨sumOp_isWeight hfo.isWeight, fun u hu ↦ ?_⟩
  rw [sumOp_apply, show (fun v : Subset d ↦ if u ⊆ v then C ^ (2 * v.card) * γ v else 0) =
    fun _ ↦ 0 from funext fun v ↦ by
      split_ifs with huv
      · rw [hfo.eq_zero_of_lt_card (hu.trans_le (Finset.card_le_card huv)), mul_zero]
      · rfl, tsum_zero]

/-- The inverse operator `invSumOp C` preserves finite-order weights on $\mathcal{M}_d$. -/
theorem IsFiniteOrderWeight.invSumOp {d : Dim} {ω : ℕ} {C : ℝ} {γ : Subset d → ℝ}
    (hfo : IsFiniteOrderWeight ω γ) (hcm : IsCompletelyMonotone γ) :
    IsFiniteOrderWeight ω (invSumOp C γ) :=
  isFiniteOrderWeight_iff.mpr ⟨invSumOp_isWeight hcm, fun u hu ↦
    le_antisymm ((invSumOp_le hcm u).trans (by rw [hfo.eq_zero_of_lt_card hu, mul_zero]))
      (invSumOp_nonneg hcm u)⟩

private lemma hasProd_mul_compl {α : Type*} (u : Finset α) {f : α → ℝ} {P : ℝ}
    (hp : HasProd (fun x : {x : α // x ∉ u} ↦ f x.1) P) :
    HasProd f ((∏ x ∈ u, f x) * P) := by
  classical
  have htend : Filter.Tendsto (fun S : Finset α ↦ (S \ u).subtype (· ∉ u))
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun W ↦
    ⟨W.map ⟨Subtype.val, Subtype.val_injective⟩, fun _ hS x hx ↦ Finset.mem_subtype.mpr
      (Finset.mem_sdiff.mpr ⟨hS (Finset.mem_map.mpr ⟨x, hx, rfl⟩), x.2⟩)⟩
  refine (((hp.comp htend).const_mul (∏ x ∈ u, f x)).congr fun _ ↦ congrArg _ <|
    Finset.prod_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, Finset.mem_subtype.mpr hx, rfl⟩)
      (fun _ _ ↦ rfl)).congr' (Filter.eventually_atTop.mpr ⟨u, fun _ huS ↦ ?_⟩)
  dsimp only; rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset huS]

/-- Explicit product-form identities for $T^\uparrow_{d,C} \gamma$ when $\gamma$ is a product
weight in $\mathcal{S}_{d,C}$. -/
theorem sumOp_prodWeight_eq {d : Dim} (C : ℝ) {γ_seq : Coord d → ℝ} (hγ : ∀ j, 0 ≤ γ_seq j)
    (hS : IsSummableWeight C (prodWeight γ_seq)) (u : Subset d) :
    Multipliable (fun j : Coord d ↦ 1 + C ^ 2 * γ_seq j) ∧
      sumOp C (prodWeight γ_seq) u = C ^ (2 * u.card) * prodWeight γ_seq u *
        ∏' j : {j : Coord d // j ∉ u}, (1 + C ^ 2 * γ_seq j.1) ∧
      sumOp C (prodWeight γ_seq) u = (∏' j : Coord d, (1 + C ^ 2 * γ_seq j)) *
        ∏ j ∈ u, (C ^ 2 * γ_seq j / (1 + C ^ 2 * γ_seq j)) := by
  let f : Coord d → ℝ := fun j ↦ C ^ 2 * γ_seq j
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ mul_nonneg (sq_nonneg C) (hγ j)
  have hfs : Summable f :=
    (hS.summable.comp_injective Finset.singleton_injective).congr fun j ↦ by simp [f]
  let g : {j : Coord d // j ∉ u} → ℝ := fun j ↦ f j.1
  have hs_w := summable_finsetProd_of_summable_nonneg (fun j : {j : Coord d // j ∉ u} ↦ hf0 j.1)
    (hfs.comp_injective Subtype.val_injective)
  have hp_all : HasProd (fun j : Coord d ↦ 1 + f j)
      ((∏ j ∈ u, (1 + f j)) * ∏' j : {j : Coord d // j ∉ u}, (1 + g j)) :=
    hasProd_mul_compl u (multipliable_one_add_of_summable_prod hs_w).hasProd
  let emb : {j : Coord d // j ∉ u} ↪ Coord d := ⟨Subtype.val, Subtype.val_injective⟩
  let φ : Finset {j : Coord d // j ∉ u} → Subset d := fun w ↦ u ∪ w.map emb
  have hdisj : ∀ w : Finset {j : Coord d // j ∉ u}, Disjoint u (w.map emb) := fun _ ↦
    Finset.disjoint_left.mpr fun _ hxu hxw ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxw; exact y.2 hxu
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ Finset.map_injective emb <| by
    simpa [φ, Finset.union_sdiff_cancel_left (hdisj w₁),
      Finset.union_sdiff_cancel_left (hdisj w₂)] using congrArg (· \ u) heq
  have heq1 : sumOp C (prodWeight γ_seq) u =
      C ^ (2 * u.card) * prodWeight γ_seq u * ∏' j : {j : Coord d // j ∉ u}, (1 + g j) := by
    rw [sumOp_apply, ← hφ_inj.tsum_eq fun v hv ↦ ⟨(v \ u).subtype (· ∉ u), by
      have huv : u ⊆ v := by by_contra h; exact hv (ite_eq_right_iff.mpr fun hc ↦ absurd hc h)
      ext x; by_cases hxu : x ∈ u <;>
        simp [φ, emb, Finset.mem_subtype, hxu, show x ∈ u → x ∈ v from fun h ↦ huv h]⟩]
    have hterm : ∀ w : Finset {j : Coord d // j ∉ u},
        (if u ⊆ φ w then C ^ (2 * (φ w).card) * prodWeight γ_seq (φ w) else 0) =
          (C ^ (2 * u.card) * prodWeight γ_seq u) * ∏ j ∈ w, g j := fun w ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd Finset.subset_union_left h,
        Finset.card_union_of_disjoint (hdisj w), mul_add, pow_add,
        prodWeight_union_of_disjoint γ_seq (hdisj w), Finset.card_map,
        pow_mul (a := C) (n := w.card), prodWeight_apply γ_seq (w.map emb), Finset.prod_map]
      dsimp [f, g, emb]; rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
    rw [tsum_congr hterm, tsum_mul_left, ← tprod_one_add hs_w]
  refine ⟨hp_all.multipliable, heq1, ?_⟩
  rw [heq1, hp_all.tprod_eq, pow_mul, pow_card_mul_prodWeight, prodWeight_apply]
  change (∏ j ∈ u, f j) * (∏' j : {j : Coord d // j ∉ u}, (1 + g j)) =
    ((∏ j ∈ u, (1 + f j)) * ∏' j : {j : Coord d // j ∉ u}, (1 + g j)) *
      ∏ j ∈ u, (f j / (1 + f j))
  have h1f_ne : (∏ j ∈ u, (1 + f j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by linarith [hf0 j]
  rw [Finset.prod_div_distrib, mul_comm (∏ j ∈ u, (1 + f j)), mul_assoc,
    mul_div_cancel₀ _ h1f_ne, mul_comm]

/-- For $C > 0$ and summable product weights, $T^\uparrow_{d,C} \gamma$ is a product weight iff
$\Gamma_\emptyset = 1$, i.e., $\gamma_j = 0$ for all $j \in [d]$. -/
theorem isProductWeight_sumOp_prodWeight_iff {d : Dim} {C : ℝ} (hC : 0 < C)
    {γ_seq : Coord d → ℝ} (hγ : ∀ j, 0 ≤ γ_seq j)
    (hS : IsSummableWeight C (prodWeight γ_seq)) :
    (IsProductWeight (sumOp C (prodWeight γ_seq)) ↔
      (∏' j : Coord d, (1 + C ^ 2 * γ_seq j)) = 1) ∧
    ((∏' j : Coord d, (1 + C ^ 2 * γ_seq j)) = 1 ↔ ∀ j, γ_seq j = 0) := by
  have hemp : sumOp C (prodWeight γ_seq) ∅ = ∏' j : Coord d, (1 + C ^ 2 * γ_seq j) := by
    simpa using (sumOp_prodWeight_eq C hγ hS ∅).2.2
  have h2 : (∏' j : Coord d, (1 + C ^ 2 * γ_seq j)) = 1 ↔ ∀ j, γ_seq j = 0 := by
    refine ⟨fun h1 j ↦ ?_, fun hz ↦ by rw [show γ_seq = 0 from funext hz]; simp⟩
    have hle := (hS.summable.sum_le_tsum ({∅, {j}} : Finset (Subset d)) fun v _ ↦
      mul_nonneg (even_pow_nonneg C v.card) (prodWeight_isWeight hγ v)).trans_eq
      (by simpa [sumOp_apply] using hemp.trans h1)
    rw [Finset.sum_pair (Finset.empty_ne_singleton j)] at hle
    simp only [Finset.card_empty, mul_zero, pow_zero, prodWeight_empty,
      Finset.card_singleton, mul_one, prodWeight_singleton] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos hC)) (hγ j)
  refine ⟨⟨fun hpw ↦ by
    obtain ⟨_, _, _, heq⟩ := isProductWeight_iff.mp hpw
    have h0 := congrFun heq ∅; rwa [hemp, prodWeight_empty] at h0,
    fun h1 ↦ ?_⟩, h2⟩
  have h0 : γ_seq = 0 := funext (h2.mp h1); subst h0
  refine isProductWeight_iff.mpr ⟨0, fun _ ↦ le_rfl, antitone_const, ?_⟩
  ext u
  rw [(sumOp_prodWeight_eq C (γ_seq := 0) (fun _ ↦ le_rfl) hS u).2.2, prodWeight_apply]; simp

/-- For any product weight $\gamma \in \mathcal{S}_{d,C}$, $T^\uparrow_{d,C} \gamma$ is a POD
weight with constant order factor $\Gamma_k = \prod_{j \in [d]} (1 + C^2 \gamma_j)$. -/
theorem isPODWeight_sumOp_prodWeight {d : Dim} {C : ℝ} {γ_seq : Coord d → ℝ}
    (hγ : ∀ j, 0 ≤ γ_seq j) (hanti : Antitone γ_seq)
    (hS : IsSummableWeight C (prodWeight γ_seq)) :
    let Γ₀ := ∏' j : Coord d, (1 + C ^ 2 * γ_seq j)
    IsPODWeightWith 1 Γ₀ (fun _ ↦ Γ₀) (fun j ↦ C ^ 2 * γ_seq j / (1 + C ^ 2 * γ_seq j)) ∧
      sumOp C (prodWeight γ_seq) =
        podWeight (fun _ ↦ Γ₀) (fun j ↦ C ^ 2 * γ_seq j / (1 + C ^ 2 * γ_seq j)) ∧
      IsPODWeight (sumOp C (prodWeight γ_seq)) := by
  intro Γ₀; have h1_le : 1 ≤ Γ₀ := by
    have h0 := sumOp_ge_self hS ∅; rw [(sumOp_prodWeight_eq C hγ hS ∅).2.2] at h0
    simpa [Γ₀] using h0
  have hpodw : IsPODWeightWith 1 Γ₀ (fun _ ↦ Γ₀)
      (fun j ↦ C ^ 2 * γ_seq j / (1 + C ^ 2 * γ_seq j)) :=
    isPODWeightWith_iff.mpr ⟨zero_lt_one, zero_lt_one.trans_le h1_le,
      fun _ _ ↦ zero_le_one.trans h1_le, fun k _ ↦ by
        rw [Real.rpow_one]
        exact le_mul_of_one_le_right (zero_le_one.trans h1_le) (by exact_mod_cast k.factorial_pos),
      fun j ↦ div_nonneg (mul_nonneg (sq_nonneg C) (hγ j))
        (by linarith [mul_nonneg (sq_nonneg C) (hγ j)]), fun i j hij ↦ by
        have hi0 := mul_nonneg (sq_nonneg C) (hγ i); have hj0 := mul_nonneg (sq_nonneg C) (hγ j)
        have hle := mul_le_mul_of_nonneg_left (hanti hij) (sq_nonneg C)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith⟩
  have heq : sumOp C (prodWeight γ_seq) =
      podWeight (fun _ ↦ Γ₀) (fun j ↦ C ^ 2 * γ_seq j / (1 + C ^ 2 * γ_seq j)) := by
    ext u; simpa [podWeight_apply, Γ₀] using (sumOp_prodWeight_eq C hγ hS u).2.2
  exact ⟨hpodw, heq, isPODWeight_iff.mpr ⟨1, Γ₀, _, _, hpodw, heq⟩⟩

private lemma antitone_two_step {d : Dim} {v₁ v₂ v₃ : ℝ} (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂) :
    Antitone (fun j : Coord d ↦ if j.1 = 1 then v₁ else if j.1 = 2 then v₂ else v₃) := by
  have h1 : ∀ k : Coord d, (k.1 = 1) ↔ ((k.1 : ℕ) = 1) :=
    fun _ ↦ ⟨congrArg PNat.val, fun h ↦ PNat.coe_injective h⟩
  have h2 : ∀ k : Coord d, (k.1 = 2) ↔ ((k.1 : ℕ) = 2) :=
    fun _ ↦ ⟨congrArg PNat.val, fun h ↦ PNat.coe_injective h⟩
  intro i j hij; dsimp only; simp only [h1, h2]
  have := i.1.pos; have : (i.1 : ℕ) ≤ (j.1 : ℕ) := hij; split_ifs <;> first | linarith | omega

/-- Counterexample for $T^\uparrow_{3,1}$ on POD weights: $\gamma_1 = 3, \gamma_2 = 2,
\gamma_3 = 1$ and $\Gamma_0 = 1, \Gamma_1 = 3, \Gamma_2 = 4, \Gamma_3 = 5$ yield a POD weight
whose image under $T^\uparrow_{3,1}$ is not a POD weight. -/
theorem not_isPODWeight_sumOp_fin3_counterexample :
    let c₁ : Coord (.fin 3) := Coord.mkFin 1 (by decide)
    let c₂ : Coord (.fin 3) := Coord.mkFin 2 (by decide)
    let c₃ : Coord (.fin 3) := Coord.mkFin 3 (by decide)
    let Γ : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 3 | 2 => 4 | _ => 5
    let γ_seq : Coord (.fin 3) → ℝ := fun j ↦ if j.1 = 1 then 3 else if j.1 = 2 then 2 else 1
    let γ := podWeight Γ γ_seq
    IsPODWeight γ ∧ sumOp 1 γ {c₂} = 68 ∧ sumOp 1 γ {c₃} = 53 ∧
      sumOp 1 γ {c₁, c₂} = 54 ∧ sumOp 1 γ {c₁, c₃} = 42 ∧ ¬ IsPODWeight (sumOp 1 γ) := by
  intro c₁ c₂ c₃ Γ γ_seq γ
  have hc12 : c₁ ≠ c₂ := by decide
  have hc13 : c₁ ≠ c₃ := by decide
  have hc23 : c₂ ≠ c₃ := by decide
  have h123 : c₁ ∉ ({c₂, c₃} : Subset (.fin 3)) := by decide
  obtain ⟨C_a, hCa_pos, hCa⟩ := exists_pod_factorial_bound_fin 3 (Γ := Γ)
    (fun k _ ↦ by dsimp [Γ]; split <;> norm_num) zero_lt_one
  have hpod : IsPODWeight γ := isPODWeight_iff.mpr ⟨1, C_a, Γ, γ_seq, isPODWeightWith_iff.mpr
    ⟨zero_lt_one, hCa_pos, fun k _ ↦ by dsimp [Γ]; split <;> norm_num, hCa,
      fun _ ↦ by dsimp [γ_seq]; split_ifs <;> norm_num,
      antitone_two_step (by norm_num) (by norm_num)⟩, rfl⟩
  have hpair : ∀ x y : Coord (.fin 3), x ≠ y → γ {x, y} = 4 * (γ_seq x * γ_seq y) := fun x y h ↦ by
    dsimp [γ]; rw [podWeight_apply, Finset.card_pair h, Finset.prod_pair h]; rfl
  have hg2 : γ {c₂} = 6 := by simp [γ, Γ, γ_seq, c₂]; norm_num
  have hg3 : γ {c₃} = 3 := by simp [γ, Γ, γ_seq, c₃]
  have hg12 : γ {c₁, c₂} = 24 := by rw [hpair _ _ hc12]; simp [γ_seq, c₁, c₂]; norm_num
  have hg13 : γ {c₁, c₃} = 12 := by rw [hpair _ _ hc13]; simp [γ_seq, c₁, c₃]; norm_num
  have hg23 : γ {c₂, c₃} = 8 := by rw [hpair _ _ hc23]; simp [γ_seq, c₂, c₃]; norm_num
  have hg123 : γ {c₁, c₂, c₃} = 30 := by
    dsimp [γ]; rw [podWeight_apply, Finset.card_insert_of_notMem h123, Finset.prod_insert h123,
      Finset.card_pair hc23, Finset.prod_pair hc23]; simp [Γ, γ_seq, c₁, c₂, c₃]; norm_num
  have heval : ∀ (u : Subset (.fin 3)) (S : Finset (Subset (.fin 3))),
      Finset.univ.filter (u ⊆ ·) = S → sumOp 1 γ u = ∑ v ∈ S, γ v := fun u S hS ↦ by
    rw [sumOp_fin_eq_sum, hS]; simp
  have hv2 : sumOp 1 γ {c₂} = 68 := by
    rw [heval _ {{c₂}, {c₁, c₂}, {c₂, c₃}, {c₁, c₂, c₃}} (by decide)]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; linarith
  have hv3 : sumOp 1 γ {c₃} = 53 := by
    rw [heval _ {{c₃}, {c₁, c₃}, {c₂, c₃}, {c₁, c₂, c₃}} (by decide)]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; linarith
  have hv12 : sumOp 1 γ {c₁, c₂} = 54 := by
    rw [heval _ {{c₁, c₂}, {c₁, c₂, c₃}} (by decide), Finset.sum_pair (by decide)]; linarith
  have hv13 : sumOp 1 γ {c₁, c₃} = 42 := by
    rw [heval _ {{c₁, c₃}, {c₁, c₂, c₃}} (by decide), Finset.sum_pair (by decide)]; linarith
  refine ⟨hpod, hv2, hv3, hv12, hv13, fun hpw ↦ ?_⟩
  obtain ⟨_, _, Γ', γ', _, heq⟩ := isPODWeight_iff.mp hpw
  have h_cross : sumOp 1 γ {c₁, c₂} * sumOp 1 γ {c₃} = sumOp 1 γ {c₁, c₃} * sumOp 1 γ {c₂} := by
    rw [heq]; simp [podWeight_apply, hc12, hc13]; ring
  rw [hv12, hv3, hv13, hv2] at h_cross; norm_num at h_cross

/-- Counterexample for $T^\downarrow_{d,C}$ ($d \ge 3$, $C > 0$): for $\gamma_1 = 1$,
$\gamma_2 = 1/2$, and $\gamma_j = 0$ ($j \ge 3$), $T^\downarrow_{d,C} \gamma$ is not POD. -/
theorem not_isPODWeight_invSumOp_prodWeight_counterexample {d : Dim}
    (hd : match d with | .fin n => 3 ≤ (n : ℕ) | .inf => True) {C : ℝ} (hC : 0 < C) :
    let c₁ : Coord d := ⟨1, d.inRange_one⟩
    let c₂ : Coord d := ⟨2, by cases d with | fin n => change 2 ≤ (n : ℕ); omega | inf => trivial⟩
    let γ_seq : Coord d → ℝ := fun j ↦ if j.1 = 1 then 1 else if j.1 = 2 then 1 / 2 else 0
    let γ := prodWeight γ_seq
    IsProductWeight γ ∧ IsCompletelyMonotone γ ∧
      invSumOp C γ {c₁} = (C ^ 2)⁻¹ / 2 ∧ invSumOp C γ {c₂} = 0 ∧
      invSumOp C γ {c₁, c₂} = (C ^ 4)⁻¹ / 2 ∧ ¬ IsPODWeight (invSumOp C γ) := by
  intro c₁ c₂ γ_seq γ
  have hc12 : c₁ ≠ c₂ := fun h ↦ by
    have h' : (1 : ℕ+) = 2 := congrArg Subtype.val h; exact absurd h' (by decide)
  have h01 : ∀ j : Coord d, 0 ≤ γ_seq j ∧ γ_seq j ≤ 1 := fun _ ↦ by
    dsimp [γ_seq]; split_ifs <;> constructor <;> norm_num
  have hpw : IsProductWeight γ := isProductWeight_iff.mpr ⟨γ_seq, fun j ↦ (h01 j).1,
    antitone_two_step (by norm_num) (by norm_num), rfl⟩
  have hcm : IsCompletelyMonotone γ := isCompletelyMonotone_prodWeight_iff.mpr h01
  have hv1 : invSumOp C γ {c₁} = (C ^ 2)⁻¹ / 2 := by
    rw [invSumOp_prodWeight_eq C hcm {c₁}]
    let x₂ : {j : Coord d // j ∉ ({c₁} : Subset d)} := ⟨c₂, by simp [hc12.symm]⟩
    rw [tprod_eq_prod (s := {x₂}) fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      have hne1 : j.1.1 ≠ 1 := fun h1 ↦ j.2 (Finset.mem_singleton.mpr (Subtype.ext h1))
      have hne2 : j.1.1 ≠ 2 := fun h2 ↦ hj (Subtype.ext (Subtype.ext h2))
      simp [γ_seq, hne1, hne2]]; simp [x₂, γ_seq, c₁, c₂]; ring
  have hv2 : invSumOp C γ {c₂} = 0 := by
    rw [invSumOp_prodWeight_eq C hcm {c₂}]
    let x₁ : {j : Coord d // j ∉ ({c₂} : Subset d)} := ⟨c₁, by simp [hc12]⟩
    obtain ⟨_, _, ⟨h0, _⟩, hle, _⟩ := hasProd_and_tprod_one_sub_coord h01 {c₂}
    rw [le_antisymm ((hle {x₁}).trans_eq (by simp [x₁, γ_seq, c₁])) h0, mul_zero]
  have hv12 : invSumOp C γ {c₁, c₂} = (C ^ 4)⁻¹ / 2 := by
    rw [invSumOp_prodWeight_eq C hcm {c₁, c₂}, tprod_eq_prod (s := ∅) fun j _ ↦ by
      have hne1 : j.1.1 ≠ 1 := fun h1 ↦ j.2 (by simp [show j.1 = c₁ from Subtype.ext h1])
      have hne2 : j.1.1 ≠ 2 := fun h2 ↦ j.2 (by simp [show j.1 = c₂ from Subtype.ext h2])
      simp [γ_seq, hne1, hne2]]; simp [prodWeight_apply, hc12, γ_seq, c₁, c₂]; ring
  refine ⟨hpw, hcm, hv1, hv2, hv12, fun hpod' ↦ ?_⟩
  obtain ⟨_, _, Γ', γ', _, heq⟩ := isPODWeight_iff.mp hpod'
  have he1 : Γ' 1 * γ' c₁ = (C ^ 2)⁻¹ / 2 := by simpa [heq, podWeight_apply] using hv1
  have he2 : Γ' 1 * γ' c₂ = 0 := by simpa [heq, podWeight_apply] using hv2
  have he12 : Γ' 2 * (γ' c₁ * γ' c₂) = (C ^ 4)⁻¹ / 2 := by
    simpa [heq, podWeight_apply, hc12] using hv12
  have hΓ1 : Γ' 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at he1; linarith [show 0 < (C ^ 2)⁻¹ / 2 by positivity]
  rw [(mul_eq_zero.mp he2).resolve_left hΓ1, mul_zero, mul_zero] at he12
  linarith [show 0 < (C ^ 4)⁻¹ / 2 by positivity]

/-- Two-sided product-weight bounds $\eta \le T^\uparrow_{d,C} \gamma \le c \cdot \eta$ for
$\gamma \in \mathcal{S}_{d,C}$, with $\eta_u = C^{2|u|} \gamma_u$ and
$c = \prod_{j \in [d]} (1 + C^2 \gamma_j) \ge 1$. -/
theorem prodWeight_sumOp_bounds {d : Dim} {C : ℝ} (hC : 0 < C) {γ_seq : Coord d → ℝ}
    (hnonneg : ∀ j, 0 ≤ γ_seq j) (hanti : Antitone γ_seq)
    (hS : IsSummableWeight C (prodWeight γ_seq)) :
    let η : Subset d → ℝ := fun u ↦ C ^ (2 * u.card) * prodWeight γ_seq u
    let c : ℝ := ∏' j : Coord d, (1 + C ^ 2 * γ_seq j)
    Multipliable (fun j : Coord d ↦ 1 + C ^ 2 * γ_seq j) ∧ 1 ≤ c ∧
      IsProductWeight η ∧ IsSummableWeight C η ∧
      ∀ u : Subset d, η u ≤ sumOp C (prodWeight γ_seq) u ∧
        sumOp C (prodWeight γ_seq) u ≤ c * η u := by
  intro η c; have hCγ0 : ∀ j, 0 ≤ C ^ 2 * γ_seq j := fun j ↦ mul_nonneg (sq_nonneg C) (hnonneg j)
  have hη_eq : η = prodWeight (fun j ↦ C ^ 2 * γ_seq j) := by
    ext u; dsimp [η]; rw [pow_mul, pow_card_mul_prodWeight]
  have hpw_η : IsProductWeight η := isProductWeight_iff.mpr ⟨fun j ↦ C ^ 2 * γ_seq j, hCγ0,
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hanti hij) (sq_nonneg C), hη_eq⟩
  have hS_η : IsSummableWeight C η := by
    cases d with
    | fin n => exact isSummableWeight_fin_iff.mpr hpw_η.isWeight
    | inf =>
      rw [hη_eq, isSummableWeight_prodWeight_iff hC hCγ0]
      exact ((isSummableWeight_prodWeight_iff hC hnonneg).mp hS).mul_left (C ^ 2)
  have hc1 : 1 ≤ c := by
    have h0 := sumOp_ge_self hS ∅; rw [(sumOp_prodWeight_eq C hnonneg hS ∅).2.2] at h0
    simpa [c] using h0
  refine ⟨(sumOp_prodWeight_eq C hnonneg hS ∅).1, hc1, hpw_η, hS_η,
    fun u ↦ ⟨sumOp_ge_self hS u, ?_⟩⟩
  rw [(sumOp_prodWeight_eq C hnonneg hS u).2.2, hη_eq, prodWeight_apply]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc1)
  gcongr with j
  · exact fun i _ ↦ div_nonneg (hCγ0 i) (by linarith [hCγ0 i])
  · exact div_le_self (hCγ0 j) (by linarith [hCγ0 j])

/-- Two-sided product-weight bounds $c' \cdot \zeta \le T^\downarrow_{d,C} \gamma \le \zeta$ and
summability equivalence for completely monotone product weights. -/
theorem prodWeight_invSumOp_bounds {d : Dim} {C : ℝ} (hC : 0 < C) {γ_seq : Coord d → ℝ}
    (hanti : Antitone γ_seq) (hcm : IsCompletelyMonotone (prodWeight γ_seq)) :
    let ζ : Subset d → ℝ := fun u ↦ (C ^ (2 * u.card))⁻¹ * prodWeight γ_seq u
    let c' : ℝ := ∏' j : Coord d, (1 - γ_seq j)
    Multipliable (fun j : Coord d ↦ 1 - γ_seq j) ∧ c' ∈ Set.Icc 0 1 ∧
      IsProductWeight ζ ∧ IsWeight ζ ∧
      (∀ u : Subset d, c' * ζ u ≤ invSumOp C (prodWeight γ_seq) u ∧
        invSumOp C (prodWeight γ_seq) u ≤ ζ u) ∧
      (IsSummableWeight C ζ ↔ IsSummableWeight C (prodWeight γ_seq)) := by
  intro ζ c'; have h01 := isCompletelyMonotone_prodWeight_iff.mp hcm
  have hC2_inv : 0 < (C ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hC)
  have hζ_eq : ζ = prodWeight (fun j ↦ (C ^ 2)⁻¹ * γ_seq j) := by
    ext u; dsimp [ζ]; rw [pow_mul, ← inv_pow, pow_card_mul_prodWeight]
  have hpw_ζ : IsProductWeight ζ := isProductWeight_iff.mpr
    ⟨fun j ↦ (C ^ 2)⁻¹ * γ_seq j, fun j ↦ mul_nonneg hC2_inv.le (h01 j).1,
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hanti hij) hC2_inv.le, hζ_eq⟩
  have hS_iff : IsSummableWeight C ζ ↔ IsSummableWeight C (prodWeight γ_seq) := by
    cases d with
    | fin n =>
      exact iff_of_true (isSummableWeight_fin_iff.mpr hpw_ζ.isWeight)
        (isSummableWeight_fin_iff.mpr (prodWeight_isWeight fun j ↦ (h01 j).1))
    | inf =>
      rw [hζ_eq, isSummableWeight_prodWeight_iff hC (fun j ↦ mul_nonneg hC2_inv.le (h01 j).1),
        isSummableWeight_prodWeight_iff hC (fun j ↦ (h01 j).1)]
      exact ⟨fun hs ↦ (hs.mul_left (C ^ 2)).congr fun _ ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hC.ne'), one_mul],
        fun hs ↦ hs.mul_left (C ^ 2)⁻¹⟩
  refine ⟨multipliable_one_sub_of_mem_Icc h01,
    (hasProd_and_tprod_one_sub_coord h01 ∅).1, hpw_ζ, hpw_ζ.isWeight,
    fun u ↦ ⟨?_, invSumOp_le hcm u⟩, hS_iff⟩
  obtain ⟨_, hp_compl, ⟨ht0, _⟩, _, _⟩ := hasProd_and_tprod_one_sub_coord h01 u
  have hc'_split :
      c' = (∏ j ∈ u, (1 - γ_seq j)) * ∏' j : {j : Coord d // j ∉ u}, (1 - γ_seq j.1) :=
    (hasProd_mul_compl u hp_compl).tprod_eq
  have hu_le1 := (prod_mem_Icc_zero_one u fun j _ ↦
    ⟨sub_nonneg.mpr (h01 j).2, sub_le_self _ (h01 j).1⟩).2
  rw [invSumOp_prodWeight_eq C hcm u,
    show (C ^ (2 * u.card))⁻¹ * prodWeight γ_seq u = ζ u from rfl, mul_comm (ζ u)]
  exact mul_le_mul_of_nonneg_right (hc'_split ▸ mul_le_of_le_one_left ht0 hu_le1)
    (hpw_ζ.isWeight u)

/-- Strict positivity characterization $\prod_{j \in [d]} (1 - \gamma_j) > 0$ for completely
monotone product weights in terms of coordinate and subset summability. -/
theorem tprod_one_sub_pos_iff {d : Dim} {γ_seq : Coord d → ℝ}
    (hcm : IsCompletelyMonotone (prodWeight γ_seq)) :
    (0 < (∏' j : Coord d, (1 - γ_seq j)) ↔ (∀ j, γ_seq j < 1) ∧ Summable γ_seq) ∧
      (0 < (∏' j : Coord d, (1 - γ_seq j)) ↔
        (∀ j, γ_seq j < 1) ∧ Summable (prodWeight γ_seq)) := by
  have h01 := isCompletelyMonotone_prodWeight_iff.mp hcm
  have h1 := (hasProd_and_tprod_one_sub_coord h01 ∅).2.2.2.2
  exact ⟨h1, h1.trans (and_congr_right' ⟨fun hs ↦
    (summable_finsetProd_of_summable_nonneg (fun j ↦ (h01 j).1) hs).congr
      fun u ↦ (prodWeight_apply γ_seq u).symm,
    fun hs ↦ (hs.comp_injective Finset.singleton_injective).congr
      fun j ↦ prodWeight_singleton γ_seq j⟩)⟩

/-- Auxiliary POD weight $\xi_u := C_a (|u|!)^a \prod_{j \in u} (2^a C^2 \gamma_j)$. -/
noncomputable def podSumOpUpperWeight {d : Dim} (C a C_a : ℝ) (γ_seq : Coord d → ℝ)
    (u : Subset d) : ℝ := C_a * (u.card.factorial : ℝ) ^ a * ∏ j ∈ u, (2 ^ a * C ^ 2 * γ_seq j)
theorem podSumOpUpperWeight_def {d : Dim} (C a C_a : ℝ) (γ_seq : Coord d → ℝ) :
    podSumOpUpperWeight C a C_a γ_seq =
      fun u ↦ C_a * (u.card.factorial : ℝ) ^ a * ∏ j ∈ u, (2 ^ a * C ^ 2 * γ_seq j) := by rfl
@[simp, grind =] theorem podSumOpUpperWeight_apply {d : Dim} (C a C_a : ℝ) (γ_seq : Coord d → ℝ)
    (u : Subset d) : podSumOpUpperWeight C a C_a γ_seq u =
      C_a * (u.card.factorial : ℝ) ^ a * ∏ j ∈ u, (2 ^ a * C ^ 2 * γ_seq j) := by rfl

/-- Series constant
$c := \sum_{w \in \mathcal{U}_d} (|w|!)^a \prod_{j \in w} (2^a C^2 \gamma_j)$. -/
noncomputable def podSumOpUpperConst {d : Dim} (C a : ℝ) (γ_seq : Coord d → ℝ) : ℝ≥0∞ :=
  ∑' w : Subset d, ENNReal.ofReal ((w.card.factorial : ℝ) ^ a * ∏ j ∈ w, (2 ^ a * C ^ 2 * γ_seq j))
theorem podSumOpUpperConst_def {d : Dim} (C a : ℝ) (γ_seq : Coord d → ℝ) :
    podSumOpUpperConst C a γ_seq = ∑' w : Subset d,
      ENNReal.ofReal ((w.card.factorial : ℝ) ^ a * ∏ j ∈ w, (2 ^ a * C ^ 2 * γ_seq j)) := by rfl

private lemma isPODWeightWith_podSumOpUpperWeight {d : Dim} {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq) :
    IsPODWeightWith a C_a (fun k ↦ C_a * (k.factorial : ℝ) ^ a)
      (fun j ↦ (2 : ℝ) ^ a * C ^ 2 * γ_seq j) ∧
    podSumOpUpperWeight C a C_a γ_seq = podWeight (fun k ↦ C_a * (k.factorial : ℝ) ^ a)
      (fun j ↦ (2 : ℝ) ^ a * C ^ 2 * γ_seq j) := by
  have h2C := mul_pos (Real.rpow_pos_of_pos zero_lt_two a) (sq_pos_of_pos hC)
  exact ⟨isPODWeightWith_iff.mpr ⟨hpod.a_pos, hpod.C_a_pos,
    fun _ _ ↦ mul_nonneg hpod.C_a_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) a),
    fun _ _ ↦ le_rfl, fun j ↦ mul_nonneg h2C.le (hpod.gamma_nonneg j),
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hpod.gamma_antitone hij) h2C.le⟩,
    by ext u; simp [podSumOpUpperWeight_apply, podWeight_apply]⟩

/-- Two-sided POD-weight bounds $\eta \le T^\uparrow_{d,C} \gamma \le c \cdot \xi$ for summable POD
weights, stated in $\mathbb{R}_{\ge 0}^\infty$ and in $\mathbb{R}$ when $c < \infty$. -/
theorem podWeight_sumOp_bounds {d : Dim} {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hS : IsSummableWeight C (podWeight Γ γ_seq)) :
    let γ := podWeight Γ γ_seq; let η : Subset d → ℝ := fun u ↦ C ^ (2 * u.card) * γ u
    let ξ := podSumOpUpperWeight C a C_a γ_seq; let c := podSumOpUpperConst C a γ_seq
    1 ≤ c ∧ IsPODWeight η ∧ IsWeight η ∧ IsPODWeight ξ ∧ IsWeight ξ ∧
      (∀ u : Subset d, η u ≤ sumOp C γ u) ∧
      (∀ u : Subset d, ENNReal.ofReal (sumOp C γ u) ≤ c * ENNReal.ofReal (ξ u)) ∧
      (∀ u : Subset d, c ≠ ⊤ → sumOp C γ u ≤ c.toReal * ξ u) := by
  intro γ η ξ c
  let t : Subset d → ℝ :=
    fun w ↦ (w.card.factorial : ℝ) ^ a * ∏ j ∈ w, ((2 : ℝ) ^ a * C ^ 2 * γ_seq j)
  have h2C := mul_pos (Real.rpow_pos_of_pos zero_lt_two a) (sq_pos_of_pos hC)
  have ht0 : ∀ w, 0 ≤ t w := fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) a)
    (Finset.prod_nonneg fun j _ ↦ mul_nonneg h2C.le (hpod.gamma_nonneg j))
  have hc1 : 1 ≤ c := (show (1 : ℝ≥0∞) = ENNReal.ofReal (t ∅) by simp [t]).trans_le
    (by dsimp [c]; rw [podSumOpUpperConst_def]; exact le_tsum (fun w ↦ ENNReal.ofReal (t w)) ∅)
  have hpod_ηw : IsPODWeightWith a C_a Γ (fun j ↦ C ^ 2 * γ_seq j) := isPODWeightWith_iff.mpr
    ⟨hpod.a_pos, hpod.C_a_pos, fun _ hk ↦ hpod.Gamma_nonneg hk, fun _ hk ↦ hpod.Gamma_le hk,
      fun j ↦ mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg j),
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hpod.gamma_antitone hij) (sq_nonneg C)⟩
  have hη_eq : η = podWeight Γ (fun j ↦ C ^ 2 * γ_seq j) := by
    ext u; dsimp [η, γ]; rw [podWeight_apply, podWeight_apply, pow_mul, Finset.prod_mul_distrib,
      Finset.prod_const]; ring
  obtain ⟨hpod_ξw, hξ_eq⟩ := isPODWeightWith_podSumOpUpperWeight hC hpod
  have hξ_w : IsWeight ξ := (show ξ = _ from hξ_eq) ▸ hpod_ξw.isWeight
  have h_enn : ∀ u : Subset d,
      ENNReal.ofReal (sumOp C γ u) ≤ c * ENNReal.ofReal (ξ u) := fun u ↦ by
    have hpt : ∀ v : Subset d, u ⊆ v → C ^ (2 * v.card) * γ v ≤ ξ u * t (v \ u) := fun v huv ↦ by
      set w := v \ u; have hd : Disjoint u w := disjoint_sdiff_self_right
      have huv_eq : u ∪ w = v := Finset.union_sdiff_of_subset huv
      have hfac_nat : (u.card + w.card).factorial ≤
          (2 ^ u.card * u.card.factorial) * (2 ^ w.card * w.card.factorial) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u.card w.card)
        rw [Nat.add_sub_cancel_left] at h1
        exact (h1.symm.le.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))).trans_eq (by rw [pow_add]; ring)
      have hp2 : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ a = ((2 : ℝ) ^ a) ^ m := fun m ↦ by
        rw [← Real.rpow_natCast 2, ← Real.rpow_mul zero_le_two, mul_comm,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hfac_r := (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hfac_nat)
        hpod.a_pos.le).trans_eq <| show _ = ((2 : ℝ) ^ a) ^ u.card * (u.card.factorial : ℝ) ^ a *
          (((2 : ℝ) ^ a) ^ w.card * (w.card.factorial : ℝ) ^ a) by
        push_cast; rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _), hp2 u.card, hp2 w.card]
      have hprod_2 : ∀ s : Subset d, ((2 : ℝ) ^ a) ^ s.card * (∏ j ∈ s, (C ^ 2 * γ_seq j)) =
          ∏ j ∈ s, ((2 : ℝ) ^ a * C ^ 2 * γ_seq j) := fun s ↦ by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring
      have hprod_v := mul_nonneg
        (Finset.prod_nonneg (s := u) fun j _ ↦ mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg j))
        (Finset.prod_nonneg (s := w) fun j _ ↦ mul_nonneg (sq_nonneg C) (hpod.gamma_nonneg j))
      calc C ^ (2 * v.card) * γ v
          = Γ v.card * ((∏ j ∈ u, (C ^ 2 * γ_seq j)) * ∏ j ∈ w, (C ^ 2 * γ_seq j)) := by
              dsimp [γ]; rw [podWeight_apply,
                show C ^ (2 * v.card) * (Γ v.card * ∏ j ∈ v, γ_seq j) =
                  Γ v.card * ((C ^ 2) ^ v.card * ∏ j ∈ v, γ_seq j) by rw [pow_mul]; ring,
                ← Finset.prod_const, ← Finset.prod_mul_distrib, ← huv_eq, Finset.prod_union hd]
        _ ≤ C_a * (((2 : ℝ) ^ a) ^ u.card * (u.card.factorial : ℝ) ^ a *
              (((2 : ℝ) ^ a) ^ w.card * (w.card.factorial : ℝ) ^ a)) *
              ((∏ j ∈ u, (C ^ 2 * γ_seq j)) * ∏ j ∈ w, (C ^ 2 * γ_seq j)) := by
            refine mul_le_mul_of_nonneg_right ((hpod.Gamma_le (d.cardInRange_card v)).trans ?_)
              hprod_v
            rw [← huv_eq, Finset.card_union_of_disjoint hd]
            exact mul_le_mul_of_nonneg_left hfac_r hpod.C_a_pos.le
        _ = ξ u * t w := by
            dsimp [ξ, t]; rw [podSumOpUpperWeight_apply, ← hprod_2 u, ← hprod_2 w]; ring
    let g : Subset d → ℝ := fun v ↦ if u ⊆ v then C ^ (2 * v.card) * γ v else 0
    have hg0 : ∀ v, 0 ≤ g v := fun v ↦ by
      dsimp [g]; split_ifs <;> [exact mul_nonneg (even_pow_nonneg C v.card) (hpod.isWeight v);
        exact le_rfl]
    have hgs := Summable.of_nonneg_of_le hg0 (fun v ↦ by
      dsimp [g]; split_ifs <;> [exact le_rfl;
        exact mul_nonneg (even_pow_nonneg C v.card) (hpod.isWeight v)]) hS.summable
    rw [sumOp_apply, show (fun v ↦ if u ⊆ v then C ^ (2 * v.card) * γ v else 0) = g from rfl,
      ENNReal.ofReal_tsum_of_nonneg hg0 hgs, tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    let F' := F.filter (u ⊆ ·); let W := F'.image (· \ u)
    have hF_real : ∑ v ∈ F, g v ≤ ξ u * ∑ w ∈ W, t w := by
      have himg : ∑ w ∈ W, t w = ∑ v ∈ F', t (v \ u) := Finset.sum_image fun _ hv₁ _ hv₂ heq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hv₁).2, heq,
          Finset.union_sdiff_of_subset (Finset.mem_filter.mp hv₂).2]
      rw [show ∑ v ∈ F, g v = ∑ v ∈ F', C ^ (2 * v.card) * γ v by
          dsimp [g, F']; rw [Finset.sum_filter], himg, Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv ↦ hpt v (Finset.mem_filter.mp hv).2
    calc ∑ v ∈ F, ENNReal.ofReal (g v)
        ≤ ENNReal.ofReal (ξ u * ∑ w ∈ W, t w) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hg0 v]
          exact ENNReal.ofReal_le_ofReal hF_real
      _ = ENNReal.ofReal (ξ u) * ∑ w ∈ W, ENNReal.ofReal (t w) := by
          rw [ENNReal.ofReal_mul (hξ_w u), ENNReal.ofReal_sum_of_nonneg fun w _ ↦ ht0 w]
      _ ≤ c * ENNReal.ofReal (ξ u) := by
          rw [mul_comm]; dsimp [c]; rw [podSumOpUpperConst_def]; gcongr; exact sum_le_tsum W
  refine ⟨hc1, isPODWeight_iff.mpr ⟨a, C_a, Γ, _, hpod_ηw, hη_eq⟩, hη_eq ▸ hpod_ηw.isWeight,
    isPODWeight_iff.mpr ⟨a, C_a, _, _, hpod_ξw, hξ_eq⟩, hξ_w,
    fun u ↦ sumOp_ge_self hS u, h_enn, fun u hc_top ↦ ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hc_top ENNReal.ofReal_ne_top) (h_enn u)
  rwa [ENNReal.toReal_ofReal (sumOp_isWeight hpod.isWeight u), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hξ_w u)] at hreal

/-- Two-sided POD-weight bounds $0 \le T^\downarrow_{d,C} \gamma \le \zeta$ for completely monotone
POD weights, with $\zeta_u = C^{-2|u|} \gamma_u$. -/
theorem podWeight_invSumOp_bounds {d : Dim} {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord d → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq)
    (hcm : IsCompletelyMonotone (podWeight Γ γ_seq)) :
    let γ := podWeight Γ γ_seq; let ζ : Subset d → ℝ := fun u ↦ (C ^ (2 * u.card))⁻¹ * γ u
    IsPODWeight ζ ∧ IsWeight ζ ∧ ∀ u : Subset d, 0 ≤ invSumOp C γ u ∧ invSumOp C γ u ≤ ζ u := by
  intro γ ζ; have hC2_inv : 0 < (C ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hC)
  have hpod_ζw : IsPODWeightWith a C_a Γ (fun j ↦ (C ^ 2)⁻¹ * γ_seq j) := isPODWeightWith_iff.mpr
    ⟨hpod.a_pos, hpod.C_a_pos, fun _ hk ↦ hpod.Gamma_nonneg hk, fun _ hk ↦ hpod.Gamma_le hk,
      fun j ↦ mul_nonneg hC2_inv.le (hpod.gamma_nonneg j),
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hpod.gamma_antitone hij) hC2_inv.le⟩
  have hζ_eq : ζ = podWeight Γ (fun j ↦ (C ^ 2)⁻¹ * γ_seq j) := by
    ext u; dsimp [ζ, γ]; rw [podWeight_apply, podWeight_apply, pow_mul, ← inv_pow,
      Finset.prod_mul_distrib, Finset.prod_const]; ring
  exact ⟨isPODWeight_iff.mpr ⟨a, C_a, Γ, _, hpod_ζw, hζ_eq⟩, hζ_eq ▸ hpod_ζw.isWeight,
    fun u ↦ ⟨invSumOp_nonneg hcm u, invSumOp_le hcm u⟩⟩

/-- Genuine counterexample on $d = 1$ showing that the secondary expression
$C_a (2^{|u|} |u|!)^a \eta_u$ neither equals `podSumOpUpperWeight` nor satisfies
$T^\uparrow_{1,1} \gamma \le c \cdot \xi_{\mathrm{alt}}$ at $u = \emptyset$. -/
theorem podSumOpUpperWeight_erratum_counterexample :
    let Γ : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 10 else 1
    let γ_seq : Coord (.fin 1) → ℝ := fun _ ↦ 1; let γ := podWeight Γ γ_seq
    let η : Subset (.fin 1) → ℝ := fun u ↦ 1 ^ (2 * u.card) * γ u
    let ξ_alt : Subset (.fin 1) → ℝ :=
      fun u ↦ 1 * ((2 ^ u.card * u.card.factorial : ℕ) : ℝ) ^ (1 : ℝ) * η u
    IsPODWeightWith 1 1 Γ γ_seq ∧ (∀ u, 0 < γ u) ∧ IsSummableWeight 1 γ ∧
      podSumOpUpperWeight 1 1 1 γ_seq ∅ ≠ ξ_alt ∅ ∧
      (podSumOpUpperConst 1 1 γ_seq).toReal * ξ_alt ∅ < sumOp 1 γ ∅ := by
  intro Γ γ_seq γ η ξ_alt; let c₁ : Coord (.fin 1) := Coord.mkFin 1 (by decide)
  have hpod : IsPODWeightWith 1 1 Γ γ_seq := isPODWeightWith_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by dsimp [Γ]; split_ifs <;> norm_num,
      fun k _ ↦ by
        rw [one_mul, Real.rpow_one]; dsimp [Γ]
        split_ifs <;> linarith [show (1 : ℝ) ≤ k.factorial from by exact_mod_cast k.factorial_pos],
      fun _ ↦ zero_le_one, antitone_const⟩
  have hpos : ∀ u : Subset (.fin 1), 0 < γ u := fun u ↦ by
    dsimp [γ]; rw [podWeight_apply]
    exact mul_pos (by dsimp [Γ]; split_ifs <;> norm_num) (Finset.prod_pos fun _ _ ↦ zero_lt_one)
  have hc : (podSumOpUpperConst 1 1 γ_seq).toReal = 3 := by
    rw [podSumOpUpperConst_def, tsum_fintype,
      show (Finset.univ : Finset (Subset (.fin 1))) = {∅, {c₁}} by decide,
      Finset.sum_pair (by decide)]
    have h0 : ((∅ : Subset (.fin 1)).card.factorial : ℝ) ^ (1 : ℝ) *
        (∏ j ∈ (∅ : Subset (.fin 1)), ((2 : ℝ) ^ (1 : ℝ) * 1 ^ 2 * γ_seq j)) = 1 := by simp [γ_seq]
    have h1 : (({c₁} : Subset (.fin 1)).card.factorial : ℝ) ^ (1 : ℝ) *
        (∏ j ∈ ({c₁} : Subset (.fin 1)), ((2 : ℝ) ^ (1 : ℝ) * 1 ^ 2 * γ_seq j)) = 2 := by
      simp [γ_seq]
    rw [h0, h1, ← ENNReal.ofReal_add zero_le_one zero_le_two,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hsum_emp : sumOp 1 γ ∅ = 11 / 10 := by
    rw [sumOp_fin_eq_sum, show (Finset.univ.filter ((∅ : Subset (.fin 1)) ⊆ ·)) = {∅, {c₁}} by
      decide, Finset.sum_pair (by decide)]; simp [γ, Γ, γ_seq]; norm_num
  have hξ : podSumOpUpperWeight 1 1 1 γ_seq ∅ = 1 := by simp
  have hξ_alt : ξ_alt ∅ = 1 / 10 := by simp [ξ_alt, η, γ, Γ]
  refine ⟨hpod, hpos, isSummableWeight_fin_iff.mpr hpod.isWeight, ?_, ?_⟩ <;>
    [rw [hξ, hξ_alt]; rw [hc, hξ_alt, hsum_emp]] <;> norm_num

private lemma fin2_rem6_pod_and_invSumOp (C : ℝ) {γ_seq : Coord (.fin 2) → ℝ}
    (h0 : ∀ j, 0 ≤ γ_seq j) (hanti : Antitone γ_seq) :
    let c₁ : Coord (.fin 2) := Coord.mkFin 1 (by decide)
    let c₂ : Coord (.fin 2) := Coord.mkFin 2 (by decide)
    let Γ : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 1 / 2 | _ => 1
    let γ := podWeight Γ γ_seq
    IsPODWeight γ ∧ (γ {c₁} = γ {c₁, c₂} → invSumOp C γ {c₁} = 0) := by
  intro c₁ c₂ Γ γ
  obtain ⟨C_a, hCa_pos, hCa⟩ := exists_pod_factorial_bound_fin 2 (Γ := Γ)
    (fun k _ ↦ by dsimp [Γ]; split <;> norm_num) zero_lt_one
  refine ⟨isPODWeight_iff.mpr ⟨1, C_a, Γ, γ_seq, isPODWeightWith_iff.mpr ⟨zero_lt_one, hCa_pos,
    fun k _ ↦ by dsimp [Γ]; split <;> norm_num, hCa, h0, hanti⟩, rfl⟩, fun heq ↦ ?_⟩
  rw [invSumOp_fin, diffOp_apply,
    show ((Finset.univ : Subset (.fin 2)) \ {c₁}).powerset = {∅, {c₂}} by decide,
    Finset.sum_pair (by decide), show ({c₁} ∪ ∅ : Subset _) = {c₁} by decide,
    show ({c₁} ∪ {c₂} : Subset _) = {c₁, c₂} by decide]; simp [heq]

/-- On $d = 2$, the literal parameters $\gamma_1 = 1, \gamma_2 = 1/2, \Gamma_1 = 1/2, \Gamma_2 = 1$
satisfy $(T^\downarrow_{2,C} \gamma)_{\{1\}} = 0$ but fail antimonotonicity and hence complete
monotonicity ($\gamma_{\{2\}} = 1/4 < 1/2 = \gamma_{\{1,2\}}$). -/
theorem rem6_literal_invSumOp_eq_zero_and_not_cm (C : ℝ) :
    let c₁ : Coord (.fin 2) := Coord.mkFin 1 (by decide)
    let Γ : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 1 / 2 | _ => 1
    let γ_seq : Coord (.fin 2) → ℝ := fun j ↦ if j.1 = 1 then 1 else 1 / 2
    let γ := podWeight Γ γ_seq
    IsPODWeight γ ∧ invSumOp C γ {c₁} = 0 ∧ ¬ IsCompletelyMonotone γ := by
  intro c₁ Γ γ_seq γ; let c₂ : Coord (.fin 2) := Coord.mkFin 2 (by decide)
  have hc12 : c₁ ≠ c₂ := by decide
  have hanti : Antitone γ_seq := by
    simpa [γ_seq] using antitone_two_step (d := .fin 2) (v₁ := 1) (v₂ := 1 / 2) (v₃ := 1 / 2)
      (by norm_num) le_rfl
  obtain ⟨hpod, hlo⟩ := fin2_rem6_pod_and_invSumOp C (γ_seq := γ_seq)
    (fun _ ↦ by dsimp [γ_seq]; split_ifs <;> norm_num) hanti
  have hg1 : γ {c₁} = 1 / 2 := by simp [γ, Γ, γ_seq, c₁]
  have hg2 : γ {c₂} = 1 / 4 := by simp [γ, Γ, γ_seq, c₂]; norm_num
  have hg12 : γ {c₁, c₂} = 1 / 2 := by
    dsimp [γ]; rw [podWeight_apply, Finset.card_pair hc12, Finset.prod_pair hc12]
    simp [Γ, γ_seq, c₁, c₂]
  exact ⟨hpod, hlo (hg1.trans hg12.symm), fun hcm ↦ by
    linarith [hcm.antitone (show ({c₂} : Subset (.fin 2)) ⊆ {c₁, c₂} by decide)]⟩

/-- Repaired sharpness witness on $d = 2$: the genuine non-product POD weight with
$\gamma_1 = \gamma_2 = 1/2$, $\Gamma_0 = 1, \Gamma_1 = 1/2, \Gamma_2 = 1$ lies in $\mathcal{M}_2$
and satisfies $(T^\downarrow_{2,C} \gamma)_{\{1\}} = 0$. -/
theorem rem6_repaired_pod_invSumOp_eq_zero (C : ℝ) :
    let c₁ : Coord (.fin 2) := Coord.mkFin 1 (by decide)
    let Γ : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 1 / 2 | _ => 1
    let γ_seq : Coord (.fin 2) → ℝ := fun _ ↦ 1 / 2; let γ := podWeight Γ γ_seq
    IsPODWeight γ ∧ (∀ u, 0 < γ u) ∧ ¬ IsProductWeight γ ∧
      IsCompletelyMonotone γ ∧ invSumOp C γ {c₁} = 0 := by
  intro c₁ Γ γ_seq γ; let c₂ : Coord (.fin 2) := Coord.mkFin 2 (by decide)
  have hc12 : c₁ ≠ c₂ := by decide
  obtain ⟨hpod, hlo⟩ := fin2_rem6_pod_and_invSumOp C (γ_seq := γ_seq)
    (fun _ ↦ by norm_num) antitone_const
  have hpos : ∀ u : Subset (.fin 2), 0 < γ u := fun u ↦ by
    dsimp [γ]; rw [podWeight_apply]
    exact mul_pos (by dsimp [Γ]; split <;> norm_num) (Finset.prod_pos fun _ _ ↦ by norm_num)
  have hg_emp : γ ∅ = 1 := by simp [γ, Γ]
  have hg1 : γ {c₁} = 1 / 4 := by simp [γ, Γ, γ_seq]; norm_num
  have hg2 : γ {c₂} = 1 / 4 := by simp [γ, Γ, γ_seq]; norm_num
  have hg12 : γ {c₁, c₂} = 1 / 4 := by
    dsimp [γ]; rw [podWeight_apply, Finset.card_pair hc12, Finset.prod_pair hc12]
    simp [Γ, γ_seq]; norm_num
  have hnot_pw : ¬ IsProductWeight γ := fun hpw ↦ by
    obtain ⟨η_seq, _, _, heq⟩ := isProductWeight_iff.mp hpw
    have h1 : η_seq c₁ = 1 / 4 := by simpa [heq] using hg1
    have h2 : η_seq c₂ = 1 / 4 := by simpa [heq] using hg2
    have h3 : η_seq c₁ * η_seq c₂ = 1 / 4 := by simpa [heq, prodWeight_apply, hc12] using hg12
    nlinarith
  have hdecomp : ∀ u : Subset (.fin 2),
      γ u = (3 / 4 : ℝ) * prodWeight (fun _ ↦ 0) u + (1 / 4 : ℝ) * prodWeight (fun _ ↦ 1) u := by
    intro u; have hu : u ∈ ({∅, {c₁}, {c₂}, {c₁, c₂}} : Finset (Subset (.fin 2))) := by
      rw [show ({∅, {c₁}, {c₂}, {c₁, c₂}} : Finset (Subset (.fin 2))) = Finset.univ by decide]
      exact Finset.mem_univ u
    rcases by simpa using hu with rfl | rfl | rfl | rfl
    · rw [hg_emp]; simp; norm_num
    · rw [hg1]; simp
    · rw [hg2]; simp
    · rw [hg12]; simp [prodWeight_apply, hc12]
  have hcm0 : IsCompletelyMonotone (prodWeight (d := .fin 2) (fun _ ↦ 0)) :=
    isCompletelyMonotone_prodWeight_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hcm1 : IsCompletelyMonotone (prodWeight (d := .fin 2) (fun _ ↦ 1)) :=
    isCompletelyMonotone_prodWeight_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hcm : IsCompletelyMonotone γ := isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ by
    rw [show diffOp v γ u = (3 / 4 : ℝ) * diffOp v (prodWeight (fun _ ↦ 0)) u +
        (1 / 4 : ℝ) * diffOp v (prodWeight (fun _ ↦ 1)) u by
      simp only [diffOp_apply, hdecomp]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact add_nonneg (mul_nonneg (by norm_num) (hcm0.diffOp_nonneg v u))
      (mul_nonneg (by norm_num) (hcm1.diffOp_nonneg v u))
  exact ⟨hpod, hpos, hnot_pw, hcm, hlo (hg1.trans hg12.symm)⟩

/-- Equivalence $c < \infty \iff \xi \in \mathcal{S}_{d,1}$ and subcritical sufficiency ($p > a$
and $\sum_{j \in \mathbb{N}} \gamma_j < \infty$) in infinite dimension. -/
theorem podSumOpUpperConst_lt_top_iff {C a C_a : ℝ} (hC : 0 < C)
    {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq) :
    (podSumOpUpperConst C a γ_seq < ⊤ ↔
      IsSummableWeight 1 (podSumOpUpperWeight C a C_a γ_seq)) ∧
    (ENNReal.ofReal a < weightDecay γ_seq → Summable γ_seq →
      IsSummableWeight 1 (podSumOpUpperWeight C a C_a γ_seq) ∧
        podSumOpUpperConst C a γ_seq < ⊤) := by
  let t : Subset .inf → ℝ :=
    fun w ↦ (w.card.factorial : ℝ) ^ a * ∏ j ∈ w, ((2 : ℝ) ^ a * C ^ 2 * γ_seq j)
  have h2C := mul_pos (Real.rpow_pos_of_pos zero_lt_two a) (sq_pos_of_pos hC)
  have ht0 : ∀ w, 0 ≤ t w := fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) a)
    (Finset.prod_nonneg fun j _ ↦ mul_nonneg h2C.le (hpod.gamma_nonneg j))
  obtain ⟨hpod_ξw, hξ_eq⟩ := isPODWeightWith_podSumOpUpperWeight hC hpod
  have hiff : podSumOpUpperConst C a γ_seq < ⊤ ↔
      IsSummableWeight 1 (podSumOpUpperWeight C a C_a γ_seq) := by
    refine ⟨fun hc ↦ ?_, fun hS ↦ ?_⟩
    · have hs_t : Summable t := summable_of_sum_le ht0 fun F ↦ by
        have hle : ENNReal.ofReal (∑ w ∈ F, t w) ≤ podSumOpUpperConst C a γ_seq := by
          rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ ht0 w, podSumOpUpperConst_def]
          exact sum_le_tsum F
        simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun w _ ↦ ht0 w)] using
          ENNReal.toReal_mono hc.ne hle
      exact isSummableWeight_iff.mpr ⟨hξ_eq ▸ hpod_ξw.isWeight,
        (hs_t.mul_left C_a).congr fun _ ↦ by simp [t, mul_assoc]⟩
    · have hs_t : Summable t := (hS.summable.mul_left C_a⁻¹).congr fun _ ↦ by
        simp [t, ← mul_assoc, inv_mul_cancel₀ hpod.C_a_pos.ne']
      rw [podSumOpUpperConst_def, show (fun w ↦ ENNReal.ofReal
        ((w.card.factorial : ℝ) ^ a * ∏ j ∈ w, ((2 : ℝ) ^ a * C ^ 2 * γ_seq j))) =
        fun w ↦ ENNReal.ofReal (t w) from rfl, ← ENNReal.ofReal_tsum_of_nonneg ht0 hs_t]
      exact ENNReal.ofReal_lt_top
  refine ⟨hiff, fun hp hs ↦ ?_⟩
  have hp' : ENNReal.ofReal a < weightDecay (fun j ↦ (2 : ℝ) ^ a * C ^ 2 * γ_seq j) := by
    rwa [weightDecay_const_mul hpod.gamma_nonneg h2C]
  have hS_ξ : IsSummableWeight 1 (podSumOpUpperWeight C a C_a γ_seq) :=
    hξ_eq ▸ (isSummableWeight_podWeight_iff_of_lt_decay zero_lt_one hpod_ξw hp'
      (by simp [hpod.C_a_pos])).mpr (hs.mul_left ((2 : ℝ) ^ a * C ^ 2))
  exact ⟨hS_ξ, hiff.mpr hS_ξ⟩

end Papers.arxiv_2604_27160
