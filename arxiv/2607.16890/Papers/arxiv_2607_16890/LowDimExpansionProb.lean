module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2607_16890.LinearIndependentCount
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Low-Dimension Product and Subfield Expansion Probability Bounds

Formalization of the probabilistic dimension bounds for low-dimension product subspaces
$\mathcal{A} \cdot \mathcal{B}$ ($\alpha \beta \le n$) and subfield expansions
$f_{\mathrm{exp}}(\mathcal{U}, \bm{x})$ ($s \dim_F \mathcal{U} \le k$) from Proposition 1,
Corollary 1, and Appendix A.2 of Ermes Franch, Chunlei Li, and Angelica Piccirillo,
*"Decoding Desarguesian spread codes beyond half minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* `finrank_mulSubspace_snoc_ne_iff_exists_scaledSubspace_inv`, `natCard_bad_extension_le`,
  `bad_extension_ratio_le`: inductive single-step failure characterization and ratio bound.
* `prob_finrank_mulSubspace_eq_mul_of_linearIndependent`,
  `prob_finrank_mulSubspace_eq_mul_of_linearIndependent_div`,
  `prob_finrank_mulSubspace_eq_mul_grassmannian`,
  `prob_finrank_mulSubspace_eq_mul_grassmannian_div`: low-dimension product expansion probability
  lower bounds ($\alpha \beta \le n$).
* `subfieldTransfer`, `map_subfieldTransfer`, `finrank_subfieldTransfer`,
  `map_mulSubspace_subfieldTransfer`, `finrank_mulSubspace_subfieldTransfer`,
  `expandSubspace_eq_mulSubspace_map_span`: transfer of a subspace $U \le a K$ into $K$.
* `single_step_expandSubspace_intersection_ratio_le`,
  `prob_finrank_expandSubspace_eq_mul_of_linearIndependent`,
  `prob_finrank_expandSubspace_eq_mul_grassmannian`: single-step intersection bound and low-degree
  subfield expansion probability bounds for $\mathcal{U} \le a K$.

## Source correspondence

* `Decoding.tex`:
  * Proposition 1 (`\label{prop: expected dimension of the expansion}`, lines 61–63, citing
    `[Aragon19, Prop. III.3]`): `prob_finrank_mulSubspace_eq_mul_of_linearIndependent`,
    `prob_finrank_mulSubspace_eq_mul_grassmannian`.
  * Corollary 1 (`\label{cor: expected dimension of the expansion}`, lines 65–68):
    `prob_finrank_expandSubspace_eq_mul_of_linearIndependent`,
    `prob_finrank_expandSubspace_eq_mul_grassmannian`.
* `Appendix.tex`:
  * Subsection A.2 (`\label{sec: proof of corollary 1}`, lines 190–210):
    `single_step_expandSubspace_intersection_ratio_le`,
    `prob_finrank_expandSubspace_eq_mul_of_linearIndependent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Low-dimension product expansion probability bounds -/

section LowDimExpansion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma mulSubspace_span_range_snoc {i : ℕ} (a : Fin i → E) (x : E) (B : Submodule F E) :
    mulSubspace (Submodule.span F (Set.range (Fin.snoc a x))) B =
      mulSubspace (Submodule.span F (Set.range a)) B ⊔ scaledSubspace F x B := by
  rw [mulSubspace_comm, ← expandSubspace_eq_mulSubspace_span, expandSubspace_snoc,
    expandSubspace_eq_mulSubspace_span, mulSubspace_comm]

/-- For an $F$-linearly independent tuple $a : \mathrm{Fin}\,i \to E$ whose product with $B$ has
full dimension $i \dim_F B$, an extension $x \notin \mathrm{span}_F(\mathrm{range}\,a)$ fails to
achieve dimension $(i+1)\dim_F B$ if and only if $x \in b^{-1}(\mathrm{span}_F(\mathrm{range}\,a)
\cdot B)$ for some nonzero $b \in B$. -/
theorem finrank_mulSubspace_snoc_ne_iff_exists_scaledSubspace_inv [FiniteDimensional F E]
    {i : ℕ} {a : Fin i → E} (B : Submodule F E)
    (hfull : Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) =
      i * Module.finrank F B)
    {x : E} (hx : x ∉ Submodule.span F (Set.range a)) :
    Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc a x))) B) ≠
        (i + 1) * Module.finrank F B ↔
      ∃ b ∈ B, b ≠ 0 ∧
        x ∈ scaledSubspace F b⁻¹ (mulSubspace (Submodule.span F (Set.range a)) B) := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h.symm ▸ Submodule.zero_mem _)
  set M := mulSubspace (Submodule.span F (Set.range a)) B
  rw [mulSubspace_span_range_snoc]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq M (scaledSubspace F x B)
  rw [hfull, finrank_scaledSubspace hx0 B] at hgrass
  have hne_iff : Module.finrank F ↥(M ⊔ scaledSubspace F x B) ≠ (i + 1) * Module.finrank F B ↔
      ¬ Disjoint M (scaledSubspace F x B) := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero, add_mul, one_mul]
    constructor <;> intro h <;> omega
  rw [hne_iff, disjoint_iff, Submodule.eq_bot_iff, not_forall]
  constructor
  · rintro ⟨z, hz⟩
    push Not at hz
    rcases hz with ⟨⟨hzM, hzxB⟩, hz0⟩
    rcases mem_scaledSubspace_iff.mp hzxB with ⟨b, hbB, rfl⟩
    have hb0 : b ≠ 0 := fun h ↦ hz0 (by simp [h])
    refine ⟨b, hbB, hb0, (mem_scaledSubspace_iff_inv_mul (inv_ne_zero hb0)).mpr ?_⟩
    rwa [inv_inv, mul_comm]
  · rintro ⟨b, hbB, hb0, hxM⟩
    refine ⟨x * b, fun h ↦ ?_⟩
    have hxbM : x * b ∈ M := by
      have h1 := (mem_scaledSubspace_iff_inv_mul (inv_ne_zero hb0)).mp hxM
      rwa [inv_inv, mul_comm] at h1
    have hzero : x * b = 0 := h ⟨hxbM, mem_scaledSubspace_iff.mpr ⟨b, hbB, rfl⟩⟩
    exact mul_ne_zero hx0 hb0 hzero

/-- At a good $i$-tuple $a$ with $\dim_F(\mathrm{span}_F(\mathrm{range}\,a) \cdot B) = i \beta$,
at most $(q^\beta - 1)(q^{i\beta} - q^i)$ vectors $x \notin \mathrm{span}_F(\mathrm{range}\,a)$
fail to increase the product dimension by $\beta$. -/
theorem natCard_bad_extension_le [Finite F] [FiniteDimensional F E] {i : ℕ} {a : Fin i → E}
    (ha : LinearIndependent F a) (B : Submodule F E)
    (hfull : Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) =
      i * Module.finrank F B) :
    Nat.card {x : E // x ∉ Submodule.span F (Set.range a) ∧
        Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc a x))) B) ≠
          (i + 1) * Module.finrank F B} ≤
      (Nat.card F ^ Module.finrank F B - 1) *
        (Nat.card F ^ (i * Module.finrank F B) - Nat.card F ^ i) := by
  classical
  have : Finite E := Module.finite_of_finite F
  set A := Submodule.span F (Set.range a)
  set M := mulSubspace A B
  let Bad := {x : E // x ∉ A ∧
    Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc a x))) B) ≠
      (i + 1) * Module.finrank F B}
  let f : Bad → Σ b : {b : B // (b : E) ≠ 0},
      {x : E // x ∉ A ∧ x ∈ scaledSubspace F (b.1 : E)⁻¹ M} := fun x ↦
    let h := (finrank_mulSubspace_snoc_ne_iff_exists_scaledSubspace_inv B hfull x.2.1).mp x.2.2
    ⟨⟨⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2.1⟩, ⟨x.1, x.2.1, h.choose_spec.2.2⟩⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (congrArg (fun p ↦ p.2.1) hxy)
  refine (Nat.card_le_card_of_injective f hf_inj).trans ?_
  have hfib : ∀ b : {b : B // (b : E) ≠ 0},
      Nat.card {x : E // x ∉ A ∧ x ∈ scaledSubspace F (b.1 : E)⁻¹ M} =
        Nat.card F ^ (i * Module.finrank F B) - Nat.card F ^ i := by
    intro ⟨⟨b, hbB⟩, hb0⟩
    have hAle : A ≤ scaledSubspace F b⁻¹ M := fun u hu ↦ by
      rw [mem_scaledSubspace_iff_inv_mul (inv_ne_zero hb0), inv_inv, mul_comm]
      exact mul_mem_mulSubspace hu hbB
    have hsum : Nat.card A + Nat.card {x : E // x ∉ A ∧ x ∈ scaledSubspace F b⁻¹ M} =
        Nat.card (scaledSubspace F b⁻¹ M) := by
      rw [← Nat.card_sum]
      refine Nat.card_congr
        { toFun := fun s ↦ match s with
            | Sum.inl ⟨u, hu⟩ => ⟨u, hAle hu⟩
            | Sum.inr ⟨u, _, hu⟩ => ⟨u, hu⟩
          invFun := fun ⟨u, hu⟩ ↦ if h : u ∈ A then Sum.inl ⟨u, h⟩ else Sum.inr ⟨u, h, hu⟩
          left_inv := fun s ↦ by
            cases s with
            | inl u => simp [u.2]
            | inr u => simp [u.2.1]
          right_inv := fun ⟨u, hu⟩ ↦ by by_cases h : u ∈ A <;> simp [h] }
    rw [natCard_submodule_eq_pow A, natCard_submodule_eq_pow, finrank_span_eq_card ha,
      Fintype.card_fin, finrank_scaledSubspace (inv_ne_zero hb0) M, hfull] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  rw [Nat.card_sigma_of_forall_card_eq hfib, mul_comm]
  have hBne : Nat.card {b : B // (b : E) ≠ 0} = Nat.card F ^ Module.finrank F B - 1 := by
    have hsum : Nat.card {b : B // (b : E) = 0} + Nat.card {b : B // (b : E) ≠ 0} = Nat.card B := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun b : B ↦ (b : E) = 0))
    have h1 : Nat.card {b : B // (b : E) = 0} = 1 := by
      have : Unique {b : B // (b : E) = 0} :=
        { default := ⟨0, rfl⟩
          uniq := fun ⟨b, hb⟩ ↦ Subtype.ext (Subtype.ext hb) }
      exact Nat.card_unique
    rw [h1, natCard_submodule_eq_pow B] at hsum
    omega
  rw [hBne]

/-- Exact rational single-step inequality: for $q \ge 2$, $\beta \ge 1$, $i < \alpha$, and
$\alpha \beta \le n$,
$\frac{(q^\beta - 1)(q^{i\beta} - q^i)}{q^n - q^i} \le \frac{q^{(i+1)\beta}}{q^n}$. -/
theorem bad_extension_ratio_le {q : ℕ} (hq : 1 < q) {α β i n : ℕ} (hβ : 1 ≤ β) (hi : i < α)
    (hαβ : α * β ≤ n) :
    (((q ^ β - 1 : ℕ) * (q ^ (i * β) - q ^ i) : ℕ) : ℚ) /
        ((q ^ n - q ^ i : ℕ) : ℚ) ≤
      (q : ℚ) ^ ((i + 1) * β) / (q : ℚ) ^ n := by
  have hi_le_n : i < n := lt_of_lt_of_le hi (le_trans (Nat.le_mul_of_pos_right α hβ) hαβ)
  have hβi_le_n : β + i ≤ n := by
    have h1 : β + i ≤ (i + 1) * β := by
      rw [add_mul, one_mul, add_comm (i * β) β]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right i hβ) β
    exact h1.trans ((Nat.mul_le_mul_right β hi).trans hαβ)
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℚ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hden1 : (0 : ℚ) < ((q ^ n - q ^ i : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq hi_le_n)
  have hden2 : (0 : ℚ) < (q : ℚ) ^ n := pow_pos hq0 n
  have h1le : 1 ≤ q ^ β := Nat.one_le_pow β q (by omega)
  have hile : q ^ i ≤ q ^ (i * β) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right i hβ)
  have hin : q ^ i ≤ q ^ n := Nat.pow_le_pow_right (by omega) hi_le_n.le
  rw [div_le_div_iff₀ hden1 hden2, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_sub hile,
    Nat.cast_sub hin]
  push_cast
  have hdiff :
      (q : ℚ) ^ ((i + 1) * β) * ((q : ℚ) ^ n - (q : ℚ) ^ i) -
        ((q : ℚ) ^ β - 1) * ((q : ℚ) ^ (i * β) - (q : ℚ) ^ i) * (q : ℚ) ^ n =
      (q : ℚ) ^ n * ((q : ℚ) ^ (β + i) - (q : ℚ) ^ i) +
        (q : ℚ) ^ (i * β) * ((q : ℚ) ^ n - (q : ℚ) ^ (β + i)) := by
    have hp1 : (q : ℚ) ^ ((i + 1) * β) = (q : ℚ) ^ (i * β) * (q : ℚ) ^ β := by
      rw [add_mul, one_mul, pow_add]
    have hp2 : (q : ℚ) ^ (β + i) = (q : ℚ) ^ β * (q : ℚ) ^ i := pow_add (q : ℚ) β i
    rw [hp1, hp2]; ring
  have hnonneg :
      0 ≤ (q : ℚ) ^ n * ((q : ℚ) ^ (β + i) - (q : ℚ) ^ i) +
        (q : ℚ) ^ (i * β) * ((q : ℚ) ^ n - (q : ℚ) ^ (β + i)) := by
    refine add_nonneg (mul_nonneg (pow_nonneg hq0.le n) ?_)
      (mul_nonneg (pow_nonneg hq0.le _) ?_)
    · exact sub_nonneg.mpr (pow_le_pow_right₀ hq1 (Nat.le_add_left i β))
    · exact sub_nonneg.mpr (pow_le_pow_right₀ hq1 hβi_le_n)
  linarith

private lemma bad_mulSubspace_ratio_le [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) (hβ : 1 ≤ Module.finrank F B) {α : ℕ}
    (hαβ : α * Module.finrank F B ≤ Module.finrank F E) :
    ∀ j ≤ α,
      (Nat.card {a : Fin j → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) ≠
            j * Module.finrank F B} : ℚ) /
        (Nat.card {a : Fin j → E // LinearIndependent F a} : ℚ) ≤
      (j : ℚ) * (Nat.card F : ℚ) ^ (α * Module.finrank F B) /
        (Nat.card F : ℚ) ^ Module.finrank F E := by
  classical
  have : Finite E := Module.finite_of_finite F
  set q := Nat.card F
  set n := Module.finrank F E
  set β := Module.finrank F B
  have hq : 1 < q := Finite.one_lt_card
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℚ) < q := lt_of_lt_of_le zero_lt_one hq1
  intro j hj
  induction j with
  | zero =>
    have hcard0 : Nat.card {a : Fin 0 → E // LinearIndependent F a ∧
        Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) ≠ 0 * β} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨a, _, hne⟩ ↦ hne (by simp [Set.range_eq_empty])⟩)
    rw [hcard0]; simp
  | succ i ih =>
    have hi_lt : i < α := hj
    have hi_le : i ≤ n := le_trans hi_lt.le (le_trans (Nat.le_mul_of_pos_right α hβ) hαβ)
    have his_le : i + 1 ≤ n := le_trans hj (le_trans (Nat.le_mul_of_pos_right α hβ) hαβ)
    let e := linearIndependentSuccEquiv (F := F) (V := E) i
    let BadNext := {b : Fin (i + 1) → E // LinearIndependent F b ∧
      Module.finrank F (mulSubspace (Submodule.span F (Set.range b)) B) ≠ (i + 1) * β}
    let BadPrev := {a : Fin i → E // LinearIndependent F a ∧
      Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) ≠ i * β}
    let GoodPrev := {a : Fin i → E // LinearIndependent F a ∧
      Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) = i * β}
    let S1 := Σ a : BadPrev, {x : E // x ∉ Submodule.span F (Set.range a.1)}
    let S2 := Σ a : GoodPrev, {x : E // x ∉ Submodule.span F (Set.range a.1) ∧
      Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc a.1 x))) B) ≠
        (i + 1) * β}
    let emb : BadNext → S1 ⊕ S2 := fun ⟨b, hb, hbad⟩ ↦
      let p := e ⟨b, hb⟩
      if h : Module.finrank F (mulSubspace (Submodule.span F (Set.range p.1.1)) B) = i * β then
        Sum.inr ⟨⟨p.1.1, p.1.2, h⟩, ⟨p.2.1, p.2.2, by
          have hsnoc : Fin.snoc p.1.1 p.2.1 = b := by
            simp only [p, e, linearIndependentSuccEquiv_fst_val,
              linearIndependentSuccEquiv_snd_val]
            exact Fin.snoc_init_self b
          rwa [hsnoc]⟩⟩
      else
        Sum.inl ⟨⟨p.1.1, p.1.2, h⟩, p.2⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨bx, hbx, hbadx⟩ ⟨by_, hby, hbady⟩ hxy
      dsimp only [emb] at hxy
      split_ifs at hxy with hx hy
      · have hinj := Sum.inr.inj hxy
        have h1 : Fin.init bx = Fin.init by_ := by
          simpa [e] using congrArg (fun (s : S2) ↦ s.1.1) hinj
        have h2 : bx (Fin.last i) = by_ (Fin.last i) := by
          simpa [e] using congrArg (fun (s : S2) ↦ s.2.1) hinj
        exact Subtype.ext (show bx = by_ by
          rw [← Fin.snoc_init_self bx, ← Fin.snoc_init_self by_, h1, h2])
      · have hinj := Sum.inl.inj hxy
        have h1 : Fin.init bx = Fin.init by_ := by
          simpa [e] using congrArg (fun (s : S1) ↦ s.1.1) hinj
        have h2 : bx (Fin.last i) = by_ (Fin.last i) := by
          simpa [e] using congrArg (fun (s : S1) ↦ s.2.1) hinj
        exact Subtype.ext (show bx = by_ by
          rw [← Fin.snoc_init_self bx, ← Fin.snoc_init_self by_, h1, h2])
    have hcard_S1 : Nat.card S1 = Nat.card BadPrev * (q ^ n - q ^ i) := by
      refine (Nat.card_sigma_of_forall_card_eq fun ⟨a, ha, _⟩ ↦ ?_).trans (mul_comm _ _)
      rw [natCard_notMem_submodule, finrank_span_eq_card ha, Fintype.card_fin]
    have hcard_S2 : Nat.card S2 ≤ Nat.card {a : Fin i → E // LinearIndependent F a} *
        ((q ^ β - 1) * (q ^ (i * β) - q ^ i)) := by
      have : Fintype GoodPrev := Fintype.ofFinite _
      have : ∀ a : GoodPrev, Fintype {x : E // x ∉ Submodule.span F (Set.range a.1) ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc a.1 x))) B) ≠
            (i + 1) * β} := fun _ ↦ Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      calc ∑ a : GoodPrev, Fintype.card {x : E // x ∉ Submodule.span F (Set.range a.1) ∧
              Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc a.1 x))) B) ≠
                (i + 1) * β}
          ≤ ∑ _a : GoodPrev, ((q ^ β - 1) * (q ^ (i * β) - q ^ i)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [← Nat.card_eq_fintype_card]
            exact natCard_bad_extension_le a.2.1 B a.2.2
        _ = Nat.card GoodPrev * ((q ^ β - 1) * (q ^ (i * β) - q ^ i)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ Nat.card {a : Fin i → E // LinearIndependent F a} *
              ((q ^ β - 1) * (q ^ (i * β) - q ^ i)) := by
            refine Nat.mul_le_mul_right _ ?_
            exact Nat.card_le_card_of_injective (fun a : GoodPrev ↦ ⟨a.1, a.2.1⟩)
              (by rintro ⟨a₁, _, _⟩ ⟨a₂, _, _⟩ h; cases h; rfl)
    have hstep_nat : Nat.card BadNext ≤
        Nat.card BadPrev * (q ^ n - q ^ i) +
          Nat.card {a : Fin i → E // LinearIndependent F a} *
            ((q ^ β - 1) * (q ^ (i * β) - q ^ i)) := by
      calc Nat.card BadNext ≤ Nat.card (S1 ⊕ S2) := Nat.card_le_card_of_injective emb hemb_inj
        _ = Nat.card S1 + Nat.card S2 := Nat.card_sum
        _ ≤ _ := by rw [hcard_S1]; exact Nat.add_le_add_left hcard_S2 _
    have hN_step : Nat.card {b : Fin (i + 1) → E // LinearIndependent F b} =
        Nat.card {a : Fin i → E // LinearIndependent F a} * (q ^ n - q ^ i) := by
      rw [natCard_linearIndependent, natCard_linearIndependent, Fin.prod_univ_castSucc]; rfl
    have hNi_pos : (0 : ℚ) < (Nat.card {a : Fin i → E // LinearIndependent F a} : ℚ) := by
      exact_mod_cast natCard_linearIndependent_pos (F := F) (V := E) hi_le
    have hsub_pos : (0 : ℚ) < ((q ^ n - q ^ i : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (lt_of_lt_of_le hi_lt
        (le_trans (Nat.le_mul_of_pos_right α hβ) hαβ)))
    have hstep_q : (Nat.card BadNext : ℚ) /
        (Nat.card {b : Fin (i + 1) → E // LinearIndependent F b} : ℚ) ≤
        (Nat.card BadPrev : ℚ) / (Nat.card {a : Fin i → E // LinearIndependent F a} : ℚ) +
          (((q ^ β - 1) * (q ^ (i * β) - q ^ i) : ℕ) : ℚ) / ((q ^ n - q ^ i : ℕ) : ℚ) := by
      rw [hN_step, Nat.cast_mul]
      calc (Nat.card BadNext : ℚ) /
            ((Nat.card {a : Fin i → E // LinearIndependent F a} : ℚ) * ((q ^ n - q ^ i : ℕ) : ℚ))
          ≤ ((Nat.card BadPrev : ℚ) * ((q ^ n - q ^ i : ℕ) : ℚ) +
              (Nat.card {a : Fin i → E // LinearIndependent F a} : ℚ) *
                (((q ^ β - 1) * (q ^ (i * β) - q ^ i) : ℕ) : ℚ)) /
            ((Nat.card {a : Fin i → E // LinearIndependent F a} : ℚ) *
              ((q ^ n - q ^ i : ℕ) : ℚ)) := by
            refine div_le_div_of_nonneg_right ?_ (mul_pos hNi_pos hsub_pos).le
            exact_mod_cast hstep_nat
        _ = _ := by
            rw [add_div, mul_div_mul_right _ _ hsub_pos.ne', mul_div_mul_left _ _ hNi_pos.ne']
    have hrat := bad_extension_ratio_le hq hβ hi_lt hαβ
    have hpow_le : (q : ℚ) ^ ((i + 1) * β) / (q : ℚ) ^ n ≤
        (q : ℚ) ^ (α * β) / (q : ℚ) ^ n :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hq1 (Nat.mul_le_mul_right β hj))
        (pow_nonneg hq0.le n)
    have hih := ih hi_lt.le
    calc (Nat.card BadNext : ℚ) /
          (Nat.card {b : Fin (i + 1) → E // LinearIndependent F b} : ℚ)
        ≤ (i : ℚ) * (q : ℚ) ^ (α * β) / (q : ℚ) ^ n + (q : ℚ) ^ (α * β) / (q : ℚ) ^ n := by
          linarith
      _ = ((i + 1 : ℕ) : ℚ) * (q : ℚ) ^ (α * β) / (q : ℚ) ^ n := by push_cast; ring

/-- **Low-dimension product expansion bound (tuple form)**: for a fixed subspace $B \le E$ of
dimension $\beta$, $\alpha \le \dim_F E$, and $\alpha \beta \le \dim_F E$, a uniformly random
$F$-linearly independent $\alpha$-tuple $a : \mathrm{Fin}\,\alpha \to E$ satisfies
$\dim_F(\mathrm{span}_F(\mathrm{range}\,a) \cdot B) = \alpha \beta$ with probability at least
$1 - \alpha |F|^{-(\dim_F E - \alpha \beta)}$. -/
theorem prob_finrank_mulSubspace_eq_mul_of_linearIndependent [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hαβ : α * Module.finrank F B ≤ Module.finrank F E) :
    1 - (α : ℚ) * (Nat.card F : ℚ) ^
        (-((Module.finrank F E - α * Module.finrank F B : ℕ) : ℤ)) ≤
      (Nat.card {a : Fin α → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) =
            α * Module.finrank F B} : ℚ) /
        (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
  have : Finite E := Module.finite_of_finite F
  set q := Nat.card F
  set n := Module.finrank F E
  set β := Module.finrank F B
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (Nat.card_pos (α := F))
  have hN_pos : (0 : ℚ) < (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
    exact_mod_cast natCard_linearIndependent_pos (F := F) (V := E) hα
  have hcomp :
      (Nat.card {a : Fin α → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) = α * β} : ℚ) /
        (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) =
      1 - (Nat.card {a : Fin α → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) ≠ α * β} : ℚ) /
        (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN_pos.ne']
    have hsum :
        Nat.card {a : Fin α → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) = α * β} +
        Nat.card {a : Fin α → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) ≠ α * β} =
        Nat.card {a : Fin α → E // LinearIndependent F a} := by
      rw [← Nat.card_sum]
      refine Nat.card_congr
        { toFun := fun s ↦ match s with
            | Sum.inl ⟨a, ha, _⟩ => ⟨a, ha⟩
            | Sum.inr ⟨a, ha, _⟩ => ⟨a, ha⟩
          invFun := fun ⟨a, ha⟩ ↦
            if h : Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) = α * β then
              Sum.inl ⟨a, ha, h⟩
            else Sum.inr ⟨a, ha, h⟩
          left_inv := fun s ↦ by
            cases s with
            | inl x => simp [x.2.2]
            | inr x => simp [x.2.2]
          right_inv := fun ⟨a, ha⟩ ↦ by
            by_cases h : Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) = α * β
            <;> simp [h] }
    exact_mod_cast hsum
  rw [hcomp, sub_le_sub_iff_left]
  by_cases hβ0 : β = 0
  · have hBbot : B = ⊥ := Submodule.finrank_eq_zero.mp hβ0
    have hbad0 : Nat.card {a : Fin α → E // LinearIndependent F a ∧
        Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) ≠ α * β} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨a, _, hne⟩ ↦ hne (by simp [hBbot, hβ0])⟩)
    rw [hbad0, Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg α) (zpow_nonneg hq0.le _)
  · have hbound := bad_mulSubspace_ratio_le B (Nat.pos_of_ne_zero hβ0) hαβ α le_rfl
    have hzpow : (α : ℚ) * (q : ℚ) ^ (α * β) / (q : ℚ) ^ n =
        (α : ℚ) * (q : ℚ) ^ (-((n - α * β : ℕ) : ℤ)) := by
      rw [mul_div_assoc, zpow_neg, zpow_natCast, div_eq_mul_inv]
      congr 1
      have hadd : α * β + (n - α * β) = n := Nat.add_sub_of_le hαβ
      nth_rw 1 [← hadd]
      rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
    exact hzpow ▸ hbound

/-- Equivalent division form of `prob_finrank_mulSubspace_eq_mul_of_linearIndependent`. -/
theorem prob_finrank_mulSubspace_eq_mul_of_linearIndependent_div [Finite F]
    [FiniteDimensional F E] (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hαβ : α * Module.finrank F B ≤ Module.finrank F E) :
    1 - (α : ℚ) / (Nat.card F : ℚ) ^ (Module.finrank F E - α * Module.finrank F B) ≤
      (Nat.card {a : Fin α → E // LinearIndependent F a ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range a)) B) =
            α * Module.finrank F B} : ℚ) /
        (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
  simpa only [zpow_neg, zpow_natCast, ← div_eq_mul_inv] using
    prob_finrank_mulSubspace_eq_mul_of_linearIndependent B hα hαβ

/-- **Low-dimension product expansion bound (Grassmannian form)**: for a fixed subspace $B \le E$
of dimension $\beta$, $\alpha \le \dim_F E$, and $\alpha \beta \le \dim_F E$, a uniformly random
$\alpha$-dimensional subspace $A \le E$ satisfies $\dim_F(A \cdot B) = \alpha \beta$ with
probability at least $1 - \alpha |F|^{-(\dim_F E - \alpha \beta)}$. -/
theorem prob_finrank_mulSubspace_eq_mul_grassmannian [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hαβ : α * Module.finrank F B ≤ Module.finrank F E) :
    1 - (α : ℚ) * (Nat.card F : ℚ) ^
        (-((Module.finrank F E - α * Module.finrank F B : ℕ) : ℤ)) ≤
      (Nat.card {A : Submodule F E // Module.finrank F A = α ∧
          Module.finrank F (mulSubspace A B) = α * Module.finrank F B} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) α : ℚ) := by
  rw [← natCard_linearIndependent_div_eq_finrank_div_qBinom hα
    (fun A ↦ Module.finrank F (mulSubspace A B) = α * Module.finrank F B)]
  exact prob_finrank_mulSubspace_eq_mul_of_linearIndependent B hα hαβ

/-- Equivalent division form of `prob_finrank_mulSubspace_eq_mul_grassmannian`. -/
theorem prob_finrank_mulSubspace_eq_mul_grassmannian_div [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hαβ : α * Module.finrank F B ≤ Module.finrank F E) :
    1 - (α : ℚ) / (Nat.card F : ℚ) ^ (Module.finrank F E - α * Module.finrank F B) ≤
      (Nat.card {A : Submodule F E // Module.finrank F A = α ∧
          Module.finrank F (mulSubspace A B) = α * Module.finrank F B} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) α : ℚ) := by
  simpa only [zpow_neg, zpow_natCast, ← div_eq_mul_inv] using
    prob_finrank_mulSubspace_eq_mul_grassmannian B hα hαβ

/-! ### 2. Transfer into an intermediate field $K$ and subfield expansion corollary -/

/-- Pullback of $a^{-1} U$ into the intermediate field $K$, turning a subspace $U \le a K$ into an
$F$-subspace of $K$. -/
noncomputable def subfieldTransfer {K : IntermediateField F E} (a : E)
    (U : Submodule F E) : Submodule F K :=
  (scaledSubspace F a⁻¹ U).comap K.val.toLinearMap

/-- Definitional expansion of `subfieldTransfer`. -/
lemma subfieldTransfer_def {K : IntermediateField F E} (a : E) (U : Submodule F E) :
    subfieldTransfer (K := K) a U = (scaledSubspace F a⁻¹ U).comap K.val.toLinearMap := by rfl

/-- When $a \neq 0$ and $U \le a K$, pushing `subfieldTransfer a U` forward into $E$ recovers
$a^{-1} U$. -/
lemma map_subfieldTransfer {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) :
    (subfieldTransfer (K := K) a U).map K.val.toLinearMap = scaledSubspace F a⁻¹ U := by
  ext z
  simp only [subfieldTransfer_def, Submodule.mem_map, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    IntermediateField.coe_val]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hz
    have hzK : z ∈ K := by
      rcases mem_scaledSubspace_iff.mp hz with ⟨u, hu, rfl⟩
      rcases mem_scaledSubspace_iff.mp (hU hu) with ⟨w, hw, rfl⟩
      rwa [inv_mul_cancel_left₀ ha]
    exact ⟨⟨z, hzK⟩, hz, rfl⟩

/-- Dimension preservation under `subfieldTransfer` for $U \le a K$ ($a \neq 0$). -/
lemma finrank_subfieldTransfer {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) :
    Module.finrank F (subfieldTransfer (K := K) a U) = Module.finrank F U := by
  have heq := (Submodule.equivMapOfInjective K.val.toLinearMap K.val.injective
    (subfieldTransfer (K := K) a U)).finrank_eq
  rw [heq, map_subfieldTransfer ha hU, finrank_scaledSubspace (inv_ne_zero ha)]

/-- Product compatibility for `subfieldTransfer`: multiplying $X \le K$ by `subfieldTransfer a U`
inside $K$ embeds as $a^{-1}(U \cdot X)$ in $E$. -/
lemma map_mulSubspace_subfieldTransfer {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (X : Submodule F K) :
    (mulSubspace X (subfieldTransfer (K := K) a U)).map K.val.toLinearMap =
      scaledSubspace F a⁻¹ (mulSubspace U (X.map K.val.toLinearMap)) := by
  rw [← scaledSubspace_mulSubspace_left, ← map_subfieldTransfer ha hU, mulSubspace_comm]
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, mulSubspace_le_iff]
    intro x hx u hu
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    exact mul_mem_mulSubspace (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hu)
  · rw [mulSubspace_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨x * u, mul_mem_mulSubspace hx hu, map_mul K.val x u⟩

/-- Dimension invariance under `subfieldTransfer` for subspace products: for $U \le a K$
($a \neq 0$) and $X \le K$,
$\dim_F(X \cdot \mathrm{subfieldTransfer}(a, U)) = \dim_F(U \cdot X)$. -/
lemma finrank_mulSubspace_subfieldTransfer {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (X : Submodule F K) :
    Module.finrank F (mulSubspace X (subfieldTransfer (K := K) a U)) =
      Module.finrank F (mulSubspace U (X.map K.val.toLinearMap)) := by
  have heq := (Submodule.equivMapOfInjective K.val.toLinearMap K.val.injective
    (mulSubspace X (subfieldTransfer (K := K) a U))).finrank_eq
  rw [heq, map_mulSubspace_subfieldTransfer ha hU, finrank_scaledSubspace (inv_ne_zero ha)]

/-- Identification of subfield expansion along a tuple $x : \iota \to K$ with the product of $U$
and the image of $\mathrm{span}_F(\mathrm{range}\,x)$ in $E$. -/
lemma expandSubspace_eq_mulSubspace_map_span {K : IntermediateField F E} {ι : Type*}
    (U : Submodule F E) (x : ι → K) :
    expandSubspace F U (fun i ↦ (x i : E)) =
      mulSubspace U ((Submodule.span F (Set.range x)).map K.val.toLinearMap) := by
  rw [expandSubspace_eq_mulSubspace_span, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Single-step intersection ratio bound for subfield expansion: for $U \le a K$ ($a \neq 0$,
$\dim_F U \ge 1$) and an $F$-linearly independent tuple $x : \mathrm{Fin}\,i \to K$ ($i < s$,
$s \dim_F U \le \dim_F K$) achieving full expansion dimension $i \dim_F U$, the fraction of
extensions $y \in K \setminus \mathrm{span}_F(\mathrm{range}\,x)$ for which
$f_{\mathrm{exp}}(U, x) \sqcap y U \neq \bot$ is at most $|F|^{(i+1)\dim_F U} / |F|^{\dim_F K}$. -/
theorem single_step_expandSubspace_intersection_ratio_le [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U : Submodule F E}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) (hUpos : 1 ≤ Module.finrank F U)
    {s i : ℕ} (hi : i < s) (hsU : s * Module.finrank F U ≤ Module.finrank F K)
    {x : Fin i → K} (hx : LinearIndependent F x)
    (hfull : Module.finrank F (expandSubspace F U (fun j ↦ (x j : E))) =
      i * Module.finrank F U) :
    (Nat.card {y : K // y ∉ Submodule.span F (Set.range x) ∧
        ¬ Disjoint (expandSubspace F U (fun j ↦ (x j : E)))
          (scaledSubspace F (y : E) U)} : ℚ) /
      (Nat.card {y : K // y ∉ Submodule.span F (Set.range x)} : ℚ) ≤
    (Nat.card F : ℚ) ^ ((i + 1) * Module.finrank F U) /
      (Nat.card F : ℚ) ^ Module.finrank F K := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  set UK := subfieldTransfer (K := K) a U
  have hdimUK : Module.finrank F UK = Module.finrank F U := finrank_subfieldTransfer ha hU
  have hfullK : Module.finrank F (mulSubspace (Submodule.span F (Set.range x)) UK) =
      i * Module.finrank F UK := by
    rw [finrank_mulSubspace_subfieldTransfer ha hU, ← expandSubspace_eq_mulSubspace_map_span,
      hfull, hdimUK]
  have hden_eq : Nat.card {y : K // y ∉ Submodule.span F (Set.range x)} =
      Nat.card F ^ Module.finrank F K - Nat.card F ^ i := by
    rw [natCard_notMem_submodule, finrank_span_eq_card hx, Fintype.card_fin]
  have hnum_eq :
      Nat.card {y : K // y ∉ Submodule.span F (Set.range x) ∧
        ¬ Disjoint (expandSubspace F U (fun j ↦ (x j : E)))
          (scaledSubspace F (y : E) U)} =
      Nat.card {y : K // y ∉ Submodule.span F (Set.range x) ∧
        Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc x y))) UK) ≠
          (i + 1) * Module.finrank F UK} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ and_congr_right fun hy ↦ ?_)
    have hy0 : (y : E) ≠ 0 := fun h ↦ hy (by
      have : y = 0 := Subtype.ext h
      exact this.symm ▸ Submodule.zero_mem _)
    have hdim_snoc :
        Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc x y))) UK) =
        Module.finrank F ↥(expandSubspace F U (fun j ↦ (x j : E)) ⊔
          scaledSubspace F (y : E) U) := by
      rw [finrank_mulSubspace_subfieldTransfer ha hU, ← expandSubspace_eq_mulSubspace_map_span]
      have hsnocE : (fun j ↦ (@Fin.snoc i (fun _ ↦ K) x y j : E)) =
          @Fin.snoc i (fun _ ↦ E) (fun j ↦ (x j : E)) (y : E) := by
        ext j; refine j.lastCases (by simp) (fun k ↦ by simp)
      rw [hsnocE, expandSubspace_snoc]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (expandSubspace F U (fun j ↦ (x j : E))) (scaledSubspace F (y : E) U)
    rw [hfull, finrank_scaledSubspace hy0 U] at hgrass
    rw [hdim_snoc, hdimUK, disjoint_iff, ← Submodule.finrank_eq_zero, add_mul, one_mul]
    constructor <;> intro h <;> omega
  rw [hnum_eq, hden_eq]
  have hden_pos : (0 : ℚ) < ((Nat.card F ^ Module.finrank F K - Nat.card F ^ i : ℕ) : ℚ) := by
    refine Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Finite.one_lt_card ?_))
    exact lt_of_lt_of_le hi (le_trans (Nat.le_mul_of_pos_right s hUpos) hsU)
  calc (Nat.card {y : K // y ∉ Submodule.span F (Set.range x) ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range (Fin.snoc x y))) UK) ≠
            (i + 1) * Module.finrank F UK} : ℚ) /
        ((Nat.card F ^ Module.finrank F K - Nat.card F ^ i : ℕ) : ℚ)
      ≤ (((Nat.card F ^ Module.finrank F UK - 1) *
            (Nat.card F ^ (i * Module.finrank F UK) - Nat.card F ^ i) : ℕ) : ℚ) /
          ((Nat.card F ^ Module.finrank F K - Nat.card F ^ i : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast natCard_bad_extension_le hx UK hfullK)
          hden_pos.le
    _ ≤ (Nat.card F : ℚ) ^ ((i + 1) * Module.finrank F U) /
          (Nat.card F : ℚ) ^ Module.finrank F K := by
        rw [hdimUK]
        exact bad_extension_ratio_le Finite.one_lt_card hUpos hi hsU

/-- **Low-dimension subfield expansion bound (tuple form)**: for an intermediate field $K$ of
$E / F$, $a \in E^\times$, $U \le a K$, $s \le \dim_F K$, and $s \dim_F U \le \dim_F K$, a
uniformly random $F$-linearly independent tuple $x : \mathrm{Fin}\,s \to K$ satisfies
$\dim_F(f_{\mathrm{exp}}(U, x)) = s \dim_F U$ with probability at least
$1 - s |F|^{-(\dim_F K - s \dim_F U)}$. -/
theorem prob_finrank_expandSubspace_eq_mul_of_linearIndependent [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U : Submodule F E}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) {s : ℕ} (hs : s ≤ Module.finrank F K)
    (hsU : s * Module.finrank F U ≤ Module.finrank F K) :
    1 - (s : ℚ) * (Nat.card F : ℚ) ^
        (-((Module.finrank F K - s * Module.finrank F U : ℕ) : ℤ)) ≤
      (Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (expandSubspace F U (fun i ↦ (x i : E))) =
            s * Module.finrank F U} : ℚ) /
        (Nat.card {x : Fin s → K // LinearIndependent F x} : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  set UK := subfieldTransfer (K := K) a U
  have hdimUK : Module.finrank F UK = Module.finrank F U := finrank_subfieldTransfer ha hU
  have heq :
      Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (expandSubspace F U (fun i ↦ (x i : E))) = s * Module.finrank F U} =
      Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (mulSubspace (Submodule.span F (Set.range x)) UK) =
            s * Module.finrank F UK} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right fun _ ↦ ?_)
    rw [finrank_mulSubspace_subfieldTransfer ha hU, ← expandSubspace_eq_mulSubspace_map_span,
      hdimUK]
  rw [heq]
  simpa only [hdimUK] using
    prob_finrank_mulSubspace_eq_mul_of_linearIndependent (F := F) (E := K) UK hs (hdimUK.symm ▸ hsU)

/-- **Low-dimension subfield expansion bound (Grassmannian form)**: for $U \le a K$ ($a \neq 0$),
$s \le \dim_F K$, and $s \dim_F U \le \dim_F K$, a uniformly random $s$-dimensional subspace
$X \le K$ satisfies $\dim_F(U \cdot X) = s \dim_F U$ with probability at least
$1 - s |F|^{-(\dim_F K - s \dim_F U)}$. -/
theorem prob_finrank_expandSubspace_eq_mul_grassmannian [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U : Submodule F E}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) {s : ℕ} (hs : s ≤ Module.finrank F K)
    (hsU : s * Module.finrank F U ≤ Module.finrank F K) :
    1 - (s : ℚ) * (Nat.card F : ℚ) ^
        (-((Module.finrank F K - s * Module.finrank F U : ℕ) : ℤ)) ≤
      (Nat.card {X : Submodule F K // Module.finrank F X = s ∧
          Module.finrank F (mulSubspace U (X.map K.val.toLinearMap)) =
            s * Module.finrank F U} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F K) s : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  set UK := subfieldTransfer (K := K) a U
  have hdimUK : Module.finrank F UK = Module.finrank F U := finrank_subfieldTransfer ha hU
  have heq :
      Nat.card {X : Submodule F K // Module.finrank F X = s ∧
          Module.finrank F (mulSubspace U (X.map K.val.toLinearMap)) = s * Module.finrank F U} =
      Nat.card {X : Submodule F K // Module.finrank F X = s ∧
          Module.finrank F (mulSubspace X UK) = s * Module.finrank F UK} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ and_congr_right fun _ ↦ ?_)
    rw [finrank_mulSubspace_subfieldTransfer ha hU, hdimUK]
  rw [heq]
  simpa only [hdimUK] using
    prob_finrank_mulSubspace_eq_mul_grassmannian (F := F) (E := K) UK hs (hdimUK.symm ▸ hsU)

end LowDimExpansion

end Papers.arxiv_2607_16890
