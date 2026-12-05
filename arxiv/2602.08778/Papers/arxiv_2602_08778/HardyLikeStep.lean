module

public import Papers.arxiv_2602_08778.HardyLike

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778
   (v2), https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# One-Step Domination and Optimal Growth (`arxiv-2602.08778`, Subsection 2.1)

Formalization under standard Lean axioms of the one-step evaluation inequalities for the
Hardy-like hierarchy below $\varepsilon_0$ (`prop:pigeonhole-one-step`,
`lem:split-cantor-normal-form`, and `thm:pigeonhole-one-step-not-ll`) from
Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778v2`).

## Main declarations

- `Papers.arxiv_2602_08778.hardyLike_add_one_step_of_cnfSeparated`: one-step domination for
  Cantor normal form separated ordinal sums $\beta \gg \alpha$ below $\varepsilon_0$: if
  $h_{\beta + \alpha}(x) = v$ for $x > 0$, then
  $h_{\{\beta\}(x) \oplus \alpha}(h(x)) = u$ for some $u \le v$ (`prop:pigeonhole-one-step`).
- `Papers.arxiv_2602_08778.split_cantor_normal_form`: splitting a Hessenberg sum
  $\beta \oplus \alpha$ into a Cantor-normal-form separated sum $\beta' + \alpha'$ preserving
  $\{\beta\}(x) \oplus \alpha = \{\beta'\}(x) \oplus \alpha'$ (`lem:split-cantor-normal-form`).
- `Papers.arxiv_2602_08778.hardyLike_nadd_one_step`: optimal growth theorem for arbitrary
  ordinals $\alpha < \varepsilon_0$ and $0 < \beta < \varepsilon_0$: if
  $h_{\beta \oplus \alpha}(x) = v$ for $x > 0$, then
  $h_{\{\beta\}(x) \oplus \alpha}(h(x)) = u$ for some $u \le v$ (`thm:pigeonhole-one-step-not-ll`).
-/

public section

namespace Papers.arxiv_2602_08778

open Ordinal

universe u

section HierarchyDomainHelpers

private lemma hardyLike_isSome_of_hardyLike {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {τ : Ordinal.{u}} {y c : ℕ} (hc : hardyLike h A τ y = some c)
    {γ : Ordinal.{u}} (hγ0 : 0 < γ) (hγ : γ < epsilon.{u} 0)
    (hcsome : (hardyLike h A γ c).isSome) : (hardyLike h A γ y).isSome := by
  induction τ using WellFoundedLT.induction generalizing y with
  | ind τ ih =>
    rcases eq_or_lt_of_le (zero_le (a := τ)) with rfl | hτ0
    · rw [hardyLike_zero, Option.some.injEq] at hc; rwa [hc]
    · have hτ := lt_epsilon0_of_hardyLike hc
      have hyA := mem_of_hardyLike_of_pos hτ0 hc
      rw [hardyLike_of_pos_of_mem hτ0 hτ hyA] at hc
      exact hardyLike_isSome_of_apply hmono hgt hγ0 hγ hyA
        (ih (ksFundSeq τ y) (ksFundSeq_lt hτ0 hτ y) hc)

private lemma hardyLike_le_of_hardyLike_of_le {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {τ : Ordinal.{u}} {x c : ℕ} (hc : hardyLike h A τ (h x) = some c)
    (hcA : c ∈ A) {γ : Ordinal.{u}} (hγ0 : 0 < γ) (hγ : γ < epsilon.{u} 0)
    {w : ℕ} (hw : hardyLike h A γ (h c) = some w) :
    ∃ u ≤ w, hardyLike h A γ (h x) = some u := by
  have hcsome :=
    hardyLike_isSome_of_apply hmono hgt hγ0 hγ hcA (Option.isSome_iff_exists.mpr ⟨w, hw⟩)
  obtain ⟨u, hu⟩ :=
    Option.isSome_iff_exists.mp (hardyLike_isSome_of_hardyLike hmono hgt hc hγ0 hγ hcsome)
  have hhx_lt_hhc : h x < h c := (hardyLike_self_le hgt hc).trans_lt (hgt c hcA)
  exact ⟨u, (hardyLike_strictMono hmono hgt hγ0 hγ hhx_lt_hhc hu hw).le, hu⟩

private lemma ksPsn_add_le_of_hardyLike_ksFundSeq {h : ℕ → ℕ} {A : Set ℕ}
    (hgt : ∀ a ∈ A, a < h a) {α : Ordinal.{u}} (hα : α < epsilon.{u} 0)
    {x c : ℕ} (hx : 0 < x) (hxA : x ∈ A)
    (hc : hardyLike h A (ksFundSeq α x) (h x) = some c) : ksPsn α + x ≤ c := by
  have hstep := hgt x hxA
  have hpsn1 := ksPsn_add_le_of_hardyLike hgt (ksFundSeq_lt_epsilon0 hα x) (by omega) hc
  have hpsn2 := ksPsn_sub_one_le_ksPsn_ksFundSeq hα hx
  omega

end HierarchyDomainHelpers

section OrdinalCNFHelpers

private lemma omega0_opow_lt_of_lt {a b : Ordinal.{u}} (hab : a < b) :
    (omega0 : Ordinal.{u}) ^ a < (omega0 : Ordinal.{u}) ^ b := by
  have h1 : (omega0 : Ordinal.{u}) ^ a = cnfEval (Finsupp.single a 1) := by simp
  rw [h1]
  refine cnfEval_lt_opow fun e he ↦ ?_
  rw [Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at he
  exact he ▸ hab

private lemma omega0_opow_mul_natCast_lt_succ_opow (γ₀ : Ordinal.{u}) (k : ℕ) :
    (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u}) <
      (omega0 : Ordinal.{u}) ^ (γ₀ + 1) := by
  rw [← cnfEval_single]
  refine cnfEval_lt_opow fun e he ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at he
  · rw [Finsupp.support_single _ hk0, Finset.mem_singleton] at he; exact he ▸ lt_add_one γ₀

private lemma omega0_opow_mul_natCast_lt_epsilon0 {γ : Ordinal.{u}}
    (hγ : γ < epsilon.{u} 0) (k : ℕ) :
    (omega0 : Ordinal.{u}) ^ γ * (Nat.cast k : Ordinal.{u}) < epsilon.{u} 0 := by
  have h1 := omega0_opow_lt_epsilon0 hγ
  induction k with
  | zero => simp
  | succ m ihm => rw [Nat.cast_succ, mul_add_one]; exact add_lt_epsilon0 ihm h1

private lemma nadd_lt_epsilon0 {α β : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hβ : β < epsilon.{u} 0) : nadd α β < epsilon.{u} 0 := by
  rw [← omega0_opow_epsilon 0] at hα hβ ⊢; exact nadd_lt_omega0_opow hα hβ

private lemma cnfSeparated_of_lt_omega0_opow {β γ₀ α : Ordinal.{u}}
    (hsep : CNFSeparated β ((omega0 : Ordinal.{u}) ^ γ₀))
    (hα : α < (omega0 : Ordinal.{u}) ^ γ₀) : CNFSeparated β α := by
  rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | _
  · exact cnfSeparated_zero_right β
  · rcases cnfSeparated_opow_right_iff.mp hsep with rfl | hb
    · exact cnfSeparated_zero_left α
    · exact Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦
        (mem_support_cnfCoeff_lt_of_lt_opow hα he₂).le.trans (hb e₁ he₁))

private lemma cnfSeparated_omega0_opow_mul_natCast {β γ₀ : Ordinal.{u}}
    (hsep : CNFSeparated β ((omega0 : Ordinal.{u}) ^ γ₀)) (k : ℕ) :
    CNFSeparated β ((omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u})) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [cnfSeparated_zero_right]
  · rcases cnfSeparated_opow_right_iff.mp hsep with rfl | hb
    · exact cnfSeparated_zero_left _
    · refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hk0,
        Finset.mem_singleton] at he₂
      exact he₂ ▸ hb e₁ he₁

private lemma cnfSeparated_omega0_opow_mul_self (γ₀ : Ordinal.{u}) (k : ℕ) :
    CNFSeparated ((omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u}))
      ((omega0 : Ordinal.{u}) ^ γ₀) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [cnfSeparated_zero_left]
  · refine cnfSeparated_opow_right_iff.mpr (Or.inr fun e he ↦ ?_)
    rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hk0,
      Finset.mem_singleton] at he
    exact he.ge

private lemma cnfSeparated_add_omega0_opow_mul_self {δ δ₀ : Ordinal.{u}}
    (hsep : CNFSeparated δ ((omega0 : Ordinal.{u}) ^ δ₀)) (k : ℕ) :
    CNFSeparated (δ + (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast k : Ordinal.{u}))
      ((omega0 : Ordinal.{u}) ^ δ₀) := by
  refine cnfSeparated_opow_right_iff.mpr (Or.inr fun e he ↦ ?_)
  rw [cnfSeparated_iff_add_eq_nadd.mp (cnfSeparated_omega0_opow_mul_natCast hsep k),
    cnfCoeff_nadd] at he
  rcases Finset.mem_union.mp (Finsupp.support_add he) with h1 | h2
  · rcases cnfSeparated_opow_right_iff.mp hsep with hb0 | hb
    · simp [hb0] at h1
    · exact hb e h1
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp at h2
    · rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hk0,
        Finset.mem_singleton] at h2
      exact h2.ge

private lemma cnfSplitTop (α γ₀ : Ordinal.{u})
    (hle : ∀ e ∈ (cnfCoeff α).support, e ≤ γ₀) :
    cnfEval ((cnfCoeff α).erase γ₀) < (omega0 : Ordinal.{u}) ^ γ₀ ∧
    α = (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast (cnfCoeff α γ₀) : Ordinal.{u}) +
      cnfEval ((cnfCoeff α).erase γ₀) := by
  have hsupp_lt : ∀ e ∈ ((cnfCoeff α).erase γ₀).support, e < γ₀ := by
    intro e he
    rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at he
    by_cases hed : e = γ₀
    · simp [hed] at he
    · simp only [hed, ↓reduceIte] at he
      exact lt_of_le_of_ne (hle e (Finsupp.mem_support_iff.mpr he)) hed
  refine ⟨cnfEval_lt_opow hsupp_lt, ?_⟩
  calc α = cnfEval (cnfCoeff α) := (cnfEval_cnfCoeff α).symm
    _ = cnfEval (Finsupp.single γ₀ (cnfCoeff α γ₀) + (cnfCoeff α).erase γ₀) := by
        rw [Finsupp.single_add_erase]
    _ = _ := cnfEval_single_add' hsupp_lt

private lemma ordPred_add_one_eq_of_ne_zero {γ : Ordinal.{u}}
    (hγ0 : γ ≠ 0) (hnlim : ¬ Order.IsSuccLimit γ) : ordPred γ + 1 = γ := by
  induction hγ : γ using Ordinal.limitRecOn with
  | zero => exact (hγ0 hγ).elim
  | add_one δ _ => rw [ordPred_add_one]
  | limit δ hlim _ => exact (hnlim (hγ ▸ hlim)).elim

private lemma shortCNF_omega0_opow_mul_natCast (γ₀ : Ordinal.{u}) {k : ℕ} (hk : 1 ≤ k) :
    shortCNFBase ((omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u})) =
      (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast (k - 1) : Ordinal.{u}) ∧
    shortCNFExp ((omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u})) = γ₀ := by
  have heq : (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast (k - 1) : Ordinal.{u}) +
      (omega0 : Ordinal.{u}) ^ γ₀ = (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u}) := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, Nat.cast_add, Nat.cast_one, mul_add_one]
  obtain ⟨h1, h2⟩ := shortCNF_unique (cnfSeparated_omega0_opow_mul_self γ₀ (k - 1)) heq
  exact ⟨h1.symm, h2.symm⟩

private lemma ksFundSeq_add_omega0_opow_mul_eq {β : Ordinal.{u}}
    (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0) {k : ℕ} (hk : 1 ≤ k)
    (hα : (omega0 : Ordinal.{u}) ^ (shortCNFExp β) * (Nat.cast k : Ordinal.{u}) <
      epsilon.{u} 0) (x : ℕ) :
    β + ksFundSeq ((omega0 : Ordinal.{u}) ^ (shortCNFExp β) * (Nat.cast k : Ordinal.{u})) x =
      nadd (ksFundSeq β x) ((omega0 : Ordinal.{u}) ^ (shortCNFExp β) *
        (Nat.cast k : Ordinal.{u})) := by
  set γ₀ := shortCNFExp β; set α := (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u})
  have hα0 : 0 < α := mul_pos (opow_pos _ omega0_pos)
    ((Nat.cast_lt (α := Ordinal.{u})).mpr (by omega : 0 < k))
  have hsep_pow : CNFSeparated β ((omega0 : Ordinal.{u}) ^ γ₀) :=
    cnfSeparated_opow_right_iff.mpr (Or.inr fun _ he ↦ shortCNFExp_le_of_mem_support he)
  have hsep_βks : CNFSeparated β (ksFundSeq α x) := by
    rcases eq_or_lt_of_le (zero_le (a := ksFundSeq α x)) with h0 | _
    · rw [← h0]; exact cnfSeparated_zero_right β
    · rcases cnfSeparated_opow_right_iff.mp hsep_pow with rfl | hb
      · exact cnfSeparated_zero_left _
      · exact Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ (Order.lt_add_one_iff.mp
          (mem_support_cnfCoeff_lt_of_lt_opow ((ksFundSeq_lt hα0 hα x).trans
            (omega0_opow_mul_natCast_lt_succ_opow γ₀ k)) he₂)).trans (hb e₁ he₁))
  rw [cnfSeparated_iff_add_eq_nadd.mp hsep_βks]; apply cnfCoeff_inj.mp
  rw [cnfCoeff_nadd, cnfCoeff_nadd]
  have h1 : (omega0 : Ordinal.{u}) ^ γ₀ =
      (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast 1 : Ordinal.{u}) := by simp
  have hβ_coeff : cnfCoeff β = cnfCoeff (shortCNFBase β) + Finsupp.single γ₀ 1 := by
    conv_lhs => rw [shortCNF_eq hβ0, cnfSeparated_iff_add_eq_nadd.mp (cnfSeparated_shortCNF β),
      cnfCoeff_nadd, h1, cnfCoeff_omega0_opow_mul_natCast]
  have hα_coeff : cnfCoeff α = Finsupp.single γ₀ (k - 1) + Finsupp.single γ₀ 1 := by
    rw [cnfCoeff_omega0_opow_mul_natCast, ← Nat.sub_add_cancel hk, Finsupp.single_add]; simp
  obtain ⟨hbase_α, hexp_α⟩ := shortCNF_omega0_opow_mul_natCast γ₀ hk
  by_cases hγ0 : γ₀ = 0
  · rw [ksFundSeq_of_shortCNFExp_eq_zero hβ0 hβ hγ0,
      ksFundSeq_of_shortCNFExp_eq_zero hα0 hα (hexp_α.trans hγ0),
      hbase_α, cnfCoeff_omega0_opow_mul_natCast, hβ_coeff, hα_coeff]; ac_rfl
  · have hγ₀_eps : γ₀ < epsilon.{u} 0 := (shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ).trans hβ
    by_cases hlim : Order.IsSuccLimit γ₀
    · have hpow_lt := omega0_opow_lt_of_lt (ksFundSeq_lt hlim.pos hγ₀_eps x)
      rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim,
        ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα (hexp_α.symm ▸ hlim), hexp_α,
        cnfSeparated_iff_add_eq_nadd.mp
          (cnfSeparated_of_lt_omega0_opow (cnfSeparated_shortCNF β) hpow_lt),
        cnfSeparated_iff_add_eq_nadd.mp
          (cnfSeparated_of_lt_omega0_opow (hexp_α.symm ▸ cnfSeparated_shortCNF α) hpow_lt),
        cnfCoeff_nadd, cnfCoeff_nadd, hbase_α, cnfCoeff_omega0_opow_mul_natCast,
        hβ_coeff, hα_coeff]; ac_rfl
    · have hpow_lt : (omega0 : Ordinal.{u}) ^ ordPred γ₀ * (Nat.cast x : Ordinal.{u}) <
          (omega0 : Ordinal.{u}) ^ γ₀ := by
        simpa [ordPred_add_one_eq_of_ne_zero hγ0 hlim] using
          omega0_opow_mul_natCast_lt_succ_opow (ordPred γ₀) x
      rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim,
        ksFundSeq_of_succ_shortCNFExp hα0 hα (hexp_α.symm ▸ hγ0) (hexp_α.symm ▸ hlim), hexp_α,
        cnfSeparated_iff_add_eq_nadd.mp
          (cnfSeparated_of_lt_omega0_opow (cnfSeparated_shortCNF β) hpow_lt),
        cnfSeparated_iff_add_eq_nadd.mp
          (cnfSeparated_of_lt_omega0_opow (hexp_α.symm ▸ cnfSeparated_shortCNF α) hpow_lt),
        cnfCoeff_nadd, cnfCoeff_nadd, hbase_α, cnfCoeff_omega0_opow_mul_natCast,
        hβ_coeff, hα_coeff]; ac_rfl

private lemma ksPsn_nadd_le_max_of_disjoint {α β : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hβ : β < epsilon.{u} 0)
    (hdisj : Disjoint (cnfCoeff α).support (cnfCoeff β).support) :
    ksPsn (nadd α β) ≤ max (ksPsn α) (ksPsn β) := by
  rw [ksPsn_eq_sup (nadd_lt_epsilon0 hα hβ)]
  refine Finset.sup_le fun e he ↦ ?_
  rw [cnfCoeff_nadd] at he
  rcases Finset.mem_union.mp (Finsupp.support_add he) with heα | heβ
  · rw [cnfCoeff_nadd, Finsupp.add_apply,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj heα), add_zero]
    exact (max_le (ksPsn_le_of_mem_support hα heα) (cnfCoeff_le_ksPsn hα e)).trans
      (le_max_left _ _)
  · rw [cnfCoeff_nadd, Finsupp.add_apply,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj heβ), zero_add]
    exact (max_le (ksPsn_le_of_mem_support hβ heβ) (cnfCoeff_le_ksPsn hβ e)).trans
      (le_max_right _ _)

private lemma ksPsn_ksFundSeq_le_max_of_le {γ e : Ordinal.{u}}
    (hγ : γ < epsilon.{u} 0) (hlim : Order.IsSuccLimit γ)
    (he : e < γ) {x : ℕ} (hx : 1 ≤ x) (hle : ksFundSeq γ x ≤ e) :
    ksPsn (ksFundSeq γ x) ≤ max (ksPsn e) x := by
  induction γ using Ordinal.limitRecOn generalizing e with
  | zero => exact (Order.IsSuccLimit.ne_zero hlim rfl).elim
  | add_one _ _ => exact (Order.not_isSuccLimit_succ _ hlim).elim
  | limit γ hlim ih =>
    have hγ0 : 0 < γ := hlim.pos
    set b := shortCNFBase γ; set η := shortCNFExp γ
    have hb_eps : b < epsilon.{u} 0 := (shortCNFBase_lt hγ0).trans hγ
    have hη_lt : η < γ := shortCNFExp_lt_of_lt_epsilon0 hγ0 hγ
    have hη_eps : η < epsilon.{u} 0 := hη_lt.trans hγ
    have hpow_eps := omega0_opow_lt_epsilon0 hη_eps
    have hη0 : η ≠ 0 := by
      intro h0
      have hγ_succ : γ = b + 1 := by conv_lhs => rw [shortCNF_eq hγ0]; simp [b, η, h0]
      rw [hγ_succ] at hlim; exact Order.not_isSuccLimit_succ b hlim
    have hks_eq : ksFundSeq γ x = b + ksFundSeq ((omega0 : Ordinal.{u}) ^ η) x := by
      conv_lhs => rw [shortCNF_eq hγ0]
      exact ksFundSeq_of_cnfSeparated hb_eps hpow_eps (cnfSeparated_shortCNF γ)
        (opow_pos _ omega0_pos) x
    rw [shortCNF_eq hγ0] at he; rw [hks_eq] at hle ⊢
    obtain ⟨e', rfl⟩ := exists_add_of_le (le_self_add.trans hle)
    have he'_lt : e' < (omega0 : Ordinal.{u}) ^ η := (add_lt_add_iff_left b).mp he
    have he'_eps : e' < epsilon.{u} 0 := he'_lt.trans hpow_eps
    have he_psn : max (ksPsn b) (ksPsn e') ≤ ksPsn (b + e') := by
      rw [cnfSeparated_iff_add_eq_nadd.mp
        (cnfSeparated_of_lt_omega0_opow (cnfSeparated_shortCNF γ) he'_lt)]
      exact (ksPsn_nadd hb_eps he'_eps).1
    have hks_pow_le := (add_le_add_iff_left b).mp hle
    have hks_pow_lt := ksFundSeq_lt (opow_pos _ omega0_pos) hpow_eps x
    rw [cnfSeparated_iff_add_eq_nadd.mp
      (cnfSeparated_of_lt_omega0_opow (cnfSeparated_shortCNF γ) hks_pow_lt)]
    have hdisj : Disjoint (cnfCoeff b).support
        (cnfCoeff (ksFundSeq ((omega0 : Ordinal.{u}) ^ η) x)).support := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF γ) with hb0 | hb
      · rw [show b = 0 from hb0] at ha1; simp at ha1
      · exact not_lt_of_ge (hb a ha1) (mem_support_cnfCoeff_lt_of_lt_opow hks_pow_lt ha2)
    have hpsn_pow : ksPsn (ksFundSeq ((omega0 : Ordinal.{u}) ^ η) x) ≤ max (ksPsn e') x := by
      by_cases hlim_η : Order.IsSuccLimit η
      · rw [ksFundSeq_opow_limit hη_eps hlim_η x] at hks_pow_le ⊢
        have hexists : ∃ a ∈ (cnfCoeff e').support, ksFundSeq η x ≤ a := by
          by_contra! hall
          exact not_lt_of_ge hks_pow_le (cnfEval_cnfCoeff e' ▸ cnfEval_lt_opow hall)
        obtain ⟨a, ha_supp, hks_le_a⟩ := hexists
        have hih := ih η hη_lt hη_eps hlim_η
          (mem_support_cnfCoeff_lt_of_lt_opow he'_lt ha_supp) hks_le_a
        rw [ksPsn_omega0_opow (ksFundSeq_lt_epsilon0 hη_eps x)]
        have ha_le_e' := ksPsn_le_of_mem_support he'_eps ha_supp
        omega
      · set ζ := ordPred η
        have hη_eq : ζ + 1 = η := ordPred_add_one_eq_of_ne_zero hη0 hlim_η
        have hζ_eps : ζ < epsilon.{u} 0 := (lt_add_one ζ).trans (hη_eq ▸ hη_eps)
        rw [← hη_eq, ksFundSeq_opow_succ hζ_eps x] at hks_pow_le ⊢
        have hx_le_coeff : x ≤ cnfCoeff e' ζ := by
          by_contra! hlt_c
          have he'_lt' : e' < (omega0 : Ordinal.{u}) ^ ζ * (Nat.cast x : Ordinal.{u}) := by
            rw [← cnfEval_cnfCoeff e', ← cnfEval_single]
            refine @cnfEval_lt_of_coeff_lt _ _ ζ ?_ fun a ha ↦ ?_
            · simp only [Finsupp.single_eq_same]; exact hlt_c
            · rw [Finsupp.single_eq_of_ne ha.ne']; by_contra hne0
              have ha_lt_η : a < ζ + 1 := hη_eq ▸ mem_support_cnfCoeff_lt_of_lt_opow
                he'_lt (Finsupp.mem_support_iff.mpr hne0)
              exact not_lt_of_ge (Order.lt_add_one_iff.mp ha_lt_η) ha
          exact not_lt_of_ge hks_pow_le he'_lt'
        rw [ksPsn_omega0_opow_mul_natCast hζ_eps hx]
        have h1 := ksPsn_le_of_mem_support he'_eps
          (Finsupp.mem_support_iff.mpr (by omega : cnfCoeff e' ζ ≠ 0))
        have h2 := cnfCoeff_le_ksPsn he'_eps ζ
        omega
    have h1 := ksPsn_nadd_le_max_of_disjoint hb_eps (ksFundSeq_lt_epsilon0 hpow_eps x) hdisj
    dsimp only [b] at h1 he_psn ⊢; omega

end OrdinalCNFHelpers

section OneStepPigeonhole

private lemma hardyLike_add_one_step_decompose {h : ℕ → ℕ} {A : Set ℕ}
    (hgt : ∀ a ∈ A, a < h a) {α β : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0)
    (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0) (hsep : CNFSeparated β α)
    {x v : ℕ} (hx : 0 < x) (hv : hardyLike h A (β + α) x = some v)
    (hα_lt : α < (omega0 : Ordinal.{u}) ^ (shortCNFExp β)) :
    ∃ c : ℕ, x ∈ A ∧ c ∈ A ∧ hardyLike h A (ksFundSeq α x) (h x) = some c ∧
      hardyLike h A (ksFundSeq β c) (h c) = some v ∧
      ksPsn α + x ≤ c ∧ x + 1 ≤ c ∧ c < h c := by
  have hsum_pos : 0 < β + α := add_pos_of_nonneg_of_pos (zero_le (a := β)) hα0
  have hxA := mem_of_hardyLike_of_pos hsum_pos hv
  rw [hardyLike_of_pos_of_mem hsum_pos (add_lt_epsilon0 hβ hα) hxA,
    ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x] at hv
  have hsep_βks := cnfSeparated_of_lt_omega0_opow (cnfSeparated_opow_right_iff.mpr
    (Or.inr fun _ he ↦ shortCNFExp_le_of_mem_support he))
    ((ksFundSeq_lt hα0 hα x).trans hα_lt)
  obtain ⟨c, hc_eq, hv_beta⟩ :=
    hardyLike_add_of_cnfSeparated (ksFundSeq_lt_epsilon0 hα x) hβ hsep_βks hv
  have hcA := mem_of_hardyLike_of_pos hβ0 hv_beta
  rw [hardyLike_of_pos_of_mem hβ0 hβ hcA] at hv_beta
  have hpsn_le := ksPsn_add_le_of_hardyLike_ksFundSeq hgt hα hx hxA hc_eq
  have hx_lt_c : x + 1 ≤ c := by
    have := hardyLike_self_le hgt hc_eq; have := hgt x hxA; omega
  exact ⟨c, hxA, hcA, hc_eq, hv_beta, hpsn_le, hx_lt_c, hgt c hcA⟩

private lemma hardyLike_add_one_step_succ_exp {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {α β : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0)
    (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0) (hsep : CNFSeparated β α)
    {x v : ℕ} (hx : 0 < x) (hv : hardyLike h A (β + α) x = some v)
    (hα_lt : α < (omega0 : Ordinal.{u}) ^ (shortCNFExp β))
    (hγ0 : shortCNFExp β ≠ 0) (hlim : ¬ Order.IsSuccLimit (shortCNFExp β)) :
    ∃ u ≤ v, hardyLike h A (nadd (ksFundSeq β x) α) (h x) = some u := by
  set γ₀ := shortCNFExp β; set δ := shortCNFBase β; set δ₀ := ordPred γ₀
  have hγ₀_eps : γ₀ < epsilon.{u} 0 := (shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ).trans hβ
  have hδ_eps : δ < epsilon.{u} 0 := (shortCNFBase_lt hβ0).trans hβ
  have hγ₀_eq : δ₀ + 1 = γ₀ := ordPred_add_one_eq_of_ne_zero hγ0 hlim
  have hδ₀_eps : δ₀ < epsilon.{u} 0 := (lt_add_one δ₀).trans (hγ₀_eq ▸ hγ₀_eps)
  have hpow_δ₀_eps := omega0_opow_lt_epsilon0 hδ₀_eps
  obtain ⟨c, hxA, hcA, hc_eq, hv_beta, hpsn_le, hx_lt_c, hc_lt_hhc⟩ :=
    hardyLike_add_one_step_decompose hgt hα0 hα hβ0 hβ hsep hx hv hα_lt
  rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim c] at hv_beta
  set k := cnfCoeff α δ₀; set α₁ := cnfEval ((cnfCoeff α).erase δ₀)
  obtain ⟨hα₁_lt, hα_split⟩ := cnfSplitTop α δ₀ fun e he ↦ Order.lt_add_one_iff.mp
    (hγ₀_eq ▸ mem_support_cnfCoeff_lt_of_lt_opow hα_lt he)
  have hsep_δ_δ₀ : CNFSeparated δ ((omega0 : Ordinal.{u}) ^ δ₀) := by
    rw [cnfSeparated_opow_right_iff]
    rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β) with hb0 | hb
    · exact Or.inl hb0
    · exact Or.inr fun e he ↦ (lt_add_one δ₀).le.trans (hγ₀_eq ▸ hb e he)
  have hsep_k_α₁ := cnfSeparated_of_lt_omega0_opow (cnfSeparated_omega0_opow_mul_self δ₀ k) hα₁_lt
  have hnadd_eq : nadd (ksFundSeq β x) α =
      δ + (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast (x + k) : Ordinal.{u}) + α₁ := by
    rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim x,
      cnfSeparated_iff_add_eq_nadd.mp (cnfSeparated_omega0_opow_mul_natCast hsep_δ_δ₀ x),
      hα_split, cnfSeparated_iff_add_eq_nadd.mp hsep_k_α₁,
      ← nadd_assoc, nadd_assoc δ, nadd_omega0_opow_mul_natCast,
      ← cnfSeparated_iff_add_eq_nadd.mp (cnfSeparated_omega0_opow_mul_natCast hsep_δ_δ₀ (x + k)),
      ← cnfSeparated_iff_add_eq_nadd.mp (cnfSeparated_of_lt_omega0_opow
        (cnfSeparated_add_omega0_opow_mul_self hsep_δ_δ₀ (x + k)) hα₁_lt)]
  have hk_le := cnfCoeff_le_ksPsn hα δ₀
  have hxk_le_c : x + k ≤ c := by omega
  have hstep_target : KSStep (δ + (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast c : Ordinal.{u}))
      (h c) (δ + (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast (x + k) : Ordinal.{u}) + α₁) := by
    rcases eq_or_lt_of_le (zero_le (a := α₁)) with hα₁0 | hα₁_pos
    · rw [← hα₁0, add_zero]
      exact KSStep.add_left hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ₀_eps c)
        (cnfSeparated_omega0_opow_mul_natCast hsep_δ_δ₀ c)
        (KSStep.omega0_opow_mul hδ₀_eps hxk_le_c (h c))
    · have hxk1_le_c : x + k + 1 ≤ c := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · omega
        · have hmul_eps := omega0_opow_mul_natCast_lt_epsilon0 hδ₀_eps k
          have hα₁_eps := hα₁_lt.trans hpow_δ₀_eps
          have hks_α : ksFundSeq α x =
              (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast k : Ordinal.{u}) + ksFundSeq α₁ x :=
            hα_split ▸ ksFundSeq_of_cnfSeparated hmul_eps hα₁_eps hsep_k_α₁ hα₁_pos x
          have hsep_k_ksα₁ := cnfSeparated_of_lt_omega0_opow
            (cnfSeparated_omega0_opow_mul_self δ₀ k)
            ((ksFundSeq_lt hα₁_pos hα₁_eps x).trans hα₁_lt)
          have hk_le_psn : k ≤ ksPsn (ksFundSeq α x) := by
            rw [hks_α, cnfSeparated_iff_add_eq_nadd.mp hsep_k_ksα₁]
            have h1 := (ksPsn_nadd hmul_eps (ksFundSeq_lt_epsilon0 hα₁_eps x)).1
            rw [ksPsn_omega0_opow_mul_natCast hδ₀_eps (Nat.pos_of_ne_zero hk0)] at h1
            exact (le_max_right _ _).trans ((le_max_left _ _).trans h1)
          have hstep_x := hgt x hxA
          have hpsn_hc :=
            ksPsn_add_le_of_hardyLike hgt (ksFundSeq_lt_epsilon0 hα x) (by omega) hc_eq
          omega
      have hstep1 := KSStep.add_left hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ₀_eps c)
        (cnfSeparated_omega0_opow_mul_natCast hsep_δ_δ₀ c)
        (KSStep.omega0_opow_mul hδ₀_eps hxk1_le_c (h c))
      have hpsn_α₁ : ksPsn α₁ ≤ ksPsn α := by
        rw [hα_split, cnfSeparated_iff_add_eq_nadd.mp hsep_k_α₁]
        exact (le_max_right _ _).trans ((ksPsn_nadd
          (omega0_opow_mul_natCast_lt_epsilon0 hδ₀_eps k) (hα₁_lt.trans hpow_δ₀_eps)).1)
      have hstep2 := KSStep.add_left
        (add_lt_epsilon0 hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ₀_eps (x + k)))
        hpow_δ₀_eps (cnfSeparated_add_omega0_opow_mul_self hsep_δ_δ₀ (x + k))
        (ksStep_of_le_of_ksPsn_lt hα₁_lt.le hpow_δ₀_eps (show ksPsn α₁ < h c by omega))
      rw [show δ + (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast (x + k + 1) : Ordinal.{u}) =
        (δ + (omega0 : Ordinal.{u}) ^ δ₀ * (Nat.cast (x + k) : Ordinal.{u})) +
          (omega0 : Ordinal.{u}) ^ δ₀ from by
        rw [Nat.cast_add, Nat.cast_one, mul_add_one, add_assoc]] at hstep1
      exact hstep1.trans hstep2
  have htarget_pos : 0 < nadd (ksFundSeq β x) α := nadd_pos_iff.mpr (Or.inr hα0)
  rw [← hnadd_eq] at hstep_target
  obtain ⟨w, hw_le_v, hw⟩ := hardyLike_le_of_ksStep hmono hgt htarget_pos
    (add_pos_of_nonneg_of_pos (zero_le (a := δ))
      (mul_pos (opow_pos _ omega0_pos) ((Nat.cast_lt (α := Ordinal.{u})).mpr (by omega : 0 < c))))
    (add_lt_epsilon0 hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ₀_eps c))
    hstep_target hv_beta
  obtain ⟨u, hu_le_w, hu⟩ := hardyLike_le_of_hardyLike_of_le hmono hgt hc_eq hcA
    htarget_pos (nadd_lt_epsilon0 (ksFundSeq_lt_epsilon0 hβ x) hα) hw
  exact ⟨u, hu_le_w.trans hw_le_v, hu⟩

private lemma hardyLike_add_one_step_limit_exp {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {α β : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0)
    (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0) (hsep : CNFSeparated β α)
    {x v : ℕ} (hx : 0 < x) (hv : hardyLike h A (β + α) x = some v)
    (hα_lt : α < (omega0 : Ordinal.{u}) ^ (shortCNFExp β))
    (hlim : Order.IsSuccLimit (shortCNFExp β)) :
    ∃ u ≤ v, hardyLike h A (nadd (ksFundSeq β x) α) (h x) = some u := by
  set γ₀ := shortCNFExp β; set δ := shortCNFBase β
  have hγ₀_eps : γ₀ < epsilon.{u} 0 := (shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ).trans hβ
  have hδ_eps : δ < epsilon.{u} 0 := (shortCNFBase_lt hβ0).trans hβ
  obtain ⟨c, _, hcA, hc_eq, hv_beta, hpsn_le, hx_lt_c, hc_lt_hhc⟩ :=
    hardyLike_add_one_step_decompose hgt hα0 hα hβ0 hβ hsep hx hv hα_lt
  rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim c] at hv_beta
  have hhc_ge_3 : 3 ≤ h c := by omega
  set ξ := ksFundSeq γ₀ x
  have hξ_lt : ξ < γ₀ := ksFundSeq_lt hlim.pos hγ₀_eps x
  have hξ_eps : ξ < epsilon.{u} 0 := hξ_lt.trans hγ₀_eps
  have hpow_ξ_eps := omega0_opow_lt_epsilon0 hξ_eps
  have hsep_δ_ξ := cnfSeparated_of_lt_omega0_opow
    (cnfSeparated_shortCNF β) (omega0_opow_lt_of_lt hξ_lt)
  have hnadd_eq : nadd (ksFundSeq β x) α = nadd δ (nadd ((omega0 : Ordinal.{u}) ^ ξ) α) := by
    rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim x,
      cnfSeparated_iff_add_eq_nadd.mp hsep_δ_ξ, nadd_assoc]
  have htarget_pos : 0 < nadd (ksFundSeq β x) α := nadd_pos_iff.mpr (Or.inr hα0)
  have htarget_eps := nadd_lt_epsilon0 (ksFundSeq_lt_epsilon0 hβ x) hα
  have hsep_δ_c := cnfSeparated_of_lt_omega0_opow (cnfSeparated_shortCNF β)
    (omega0_opow_lt_of_lt (ksFundSeq_lt hlim.pos hγ₀_eps c))
  have hsrc_pos : 0 < δ + (omega0 : Ordinal.{u}) ^ (ksFundSeq γ₀ c) :=
    add_pos_of_nonneg_of_pos (zero_le (a := δ)) (opow_pos _ omega0_pos)
  have hsrc_eps : δ + (omega0 : Ordinal.{u}) ^ (ksFundSeq γ₀ c) < epsilon.{u} 0 :=
    add_lt_epsilon0 hδ_eps (omega0_opow_lt_epsilon0 (ksFundSeq_lt_epsilon0 hγ₀_eps c))
  rcases lt_or_ge α ((omega0 : Ordinal.{u}) ^ ξ) with hα_small | hα_large
  · have hstep_ξ : KSStep (ksFundSeq γ₀ c) (h c) (ξ + 1) := by
      have h1 := KSStep.ksFundSeq_of_lt hγ₀_eps (by omega : 1 ≤ 2) (Nat.le_succ x)
      have hlt1 := ksFundSeq_strictMono_of_isSuccLimit hγ₀_eps hlim (Nat.lt_succ_self x)
      have h2 : KSStep (ksFundSeq γ₀ (x + 1)) 3 (ξ + 1) := by
        rcases eq_or_lt_of_le (Order.add_one_le_of_lt hlt1) with heq1 | hlt2
        · rw [heq1]; exact KSStep.refl _ _
        · exact h1.succ_step (ksFundSeq_lt_epsilon0 hγ₀_eps (x + 1)) (by omega : 1 ≤ 2) hlt2
      exact (KSStep.ksFundSeq_of_lt hγ₀_eps (by omega : 1 ≤ h c) hx_lt_c).trans
        (h2.mono_index (ksFundSeq_lt_epsilon0 hγ₀_eps (x + 1)) (by omega : 1 ≤ 3) hhc_ge_3)
    have hstep_pow : KSStep ((omega0 : Ordinal.{u}) ^ (ksFundSeq γ₀ c)) (h c)
        ((omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 3 : Ordinal.{u})) := by
      refine (hstep_ξ.omega0_opow (ksFundSeq_lt_epsilon0 hγ₀_eps c) (by omega : 1 ≤ h c)).trans
        (KSStep.step ?_)
      rw [ksFundSeq_opow_succ hξ_eps (h c)]
      exact KSStep.omega0_opow_mul hξ_eps hhc_ge_3 (h c)
    obtain ⟨v₁, hv₁_le_v, hv₁⟩ := hardyLike_le_of_ksStep hmono hgt
      (add_pos_of_nonneg_of_pos (zero_le (a := δ))
        (mul_pos (opow_pos _ omega0_pos) (Nat.cast_lt.mpr (by omega : 0 < 3))))
      hsrc_pos hsrc_eps (KSStep.add_left hδ_eps
        (omega0_opow_lt_epsilon0 (ksFundSeq_lt_epsilon0 hγ₀_eps c)) hsep_δ_c hstep_pow) hv_beta
    rw [show δ + (omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 3 : Ordinal.{u}) =
      (δ + (omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 2 : Ordinal.{u})) +
        (omega0 : Ordinal.{u}) ^ ξ from by
      rw [show (Nat.cast 3 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) + 1 from by
        rw [← Nat.cast_one, ← Nat.cast_add], mul_add_one, add_assoc]] at hv₁
    obtain ⟨d, hd_eq, hv₁_d⟩ := hardyLike_add_of_cnfSeparated hpow_ξ_eps
      (add_lt_epsilon0 hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hξ_eps 2))
      (cnfSeparated_add_omega0_opow_mul_self hsep_δ_ξ 2) hv₁
    have hpsn_d := ksPsn_add_le_of_hardyLike hgt hpow_ξ_eps (by omega : 1 ≤ h c) hd_eq
    have hhc_le_d := hardyLike_self_le hgt hd_eq
    have hdisj_ξ : Disjoint (cnfCoeff ((omega0 : Ordinal.{u}) ^ ξ)).support
        (cnfCoeff α).support := by
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1 : (omega0 : Ordinal.{u}) ^ ξ =
          (omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 1 : Ordinal.{u}) := by simp
      rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he1
      subst e; exact lt_irrefl _ (mem_support_cnfCoeff_lt_of_lt_opow hα_small he2)
    have hpsn_nadd_lt_d : ksPsn (nadd ((omega0 : Ordinal.{u}) ^ ξ) α) < d := by
      have h1 := ksPsn_nadd_le_max_of_disjoint hpow_ξ_eps (hα_small.trans hpow_ξ_eps) hdisj_ξ
      omega
    have hnadd_le_mul2 : nadd ((omega0 : Ordinal.{u}) ^ ξ) α ≤
        (omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 2 : Ordinal.{u}) := by
      have hsep_ξ_α := cnfSeparated_of_lt_omega0_opow
        (cnfSeparated_omega0_opow_mul_self ξ 1) hα_small
      rw [Nat.cast_one, mul_one] at hsep_ξ_α
      rw [← cnfSeparated_iff_add_eq_nadd.mp hsep_ξ_α,
        show (Nat.cast 2 : Ordinal.{u}) = (1 : Ordinal.{u}) + 1 from by
          rw [← Nat.cast_one, ← Nat.cast_add], mul_add_one, mul_one]
      exact add_le_add_right hα_small.le _
    have hstep_d : KSStep (δ + (omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 2 : Ordinal.{u})) d
        (nadd (ksFundSeq β x) α) := by
      have hlt_pow_γ₀ := hnadd_le_mul2.trans_lt ((omega0_opow_mul_natCast_lt_succ_opow ξ 2).trans_le
        ((omega0_opow_lt_of_lt (hlim.add_one_lt hξ_lt)).le))
      rw [hnadd_eq, ← cnfSeparated_iff_add_eq_nadd.mp
        (cnfSeparated_of_lt_omega0_opow (cnfSeparated_shortCNF β) hlt_pow_γ₀)]
      exact KSStep.add_left hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hξ_eps 2)
        (cnfSeparated_omega0_opow_mul_natCast hsep_δ_ξ 2)
        (ksStep_of_le_of_ksPsn_lt hnadd_le_mul2 (omega0_opow_mul_natCast_lt_epsilon0 hξ_eps 2)
          hpsn_nadd_lt_d)
    obtain ⟨w, hw_le_v₁, hw⟩ := hardyLike_le_of_ksStep hmono hgt htarget_pos
      (add_pos_of_nonneg_of_pos (zero_le (a := δ))
        (mul_pos (opow_pos _ omega0_pos) (Nat.cast_lt.mpr (by omega : 0 < 2))))
      (add_lt_epsilon0 hδ_eps (omega0_opow_mul_natCast_lt_epsilon0 hξ_eps 2)) hstep_d hv₁_d
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
      (hardyLike_isSome_of_hardyLike hmono hgt hc_eq htarget_pos htarget_eps
        (hardyLike_isSome_of_apply hmono hgt htarget_pos htarget_eps hcA
          (hardyLike_isSome_of_hardyLike hmono hgt hd_eq htarget_pos htarget_eps
            (Option.isSome_iff_exists.mpr ⟨w, hw⟩))))
    have hhx_le_c := hardyLike_self_le hgt hc_eq
    have hu_lt_w :=
      hardyLike_strictMono hmono hgt htarget_pos htarget_eps (by omega : h x < d) hu hw
    exact ⟨u, hu_lt_w.le.trans (hw_le_v₁.trans hv₁_le_v), hu⟩
  · have hexists : ∃ e ∈ (cnfCoeff α).support, ξ ≤ e := by
      by_contra! hall
      exact not_lt_of_ge hα_large (cnfEval_cnfCoeff α ▸ cnfEval_lt_opow hall)
    obtain ⟨e, he_supp, hξ_le_e⟩ := hexists
    have hξ_psn : ksPsn ξ ≤ c := by
      have h1 := ksPsn_ksFundSeq_le_max_of_le hγ₀_eps hlim
        (mem_support_cnfCoeff_lt_of_lt_opow hα_lt he_supp) hx hξ_le_e
      have h2 := ksPsn_le_of_mem_support hα he_supp
      change ksPsn (ksFundSeq γ₀ x) ≤ c; omega
    have hpsn_nadd_lt_hhc : ksPsn (nadd ((omega0 : Ordinal.{u}) ^ ξ) α) < h c := by
      rw [ksPsn_eq_sup (nadd_lt_epsilon0 hpow_ξ_eps hα)]
      have hsup_le : ((cnfCoeff (nadd ((omega0 : Ordinal.{u}) ^ ξ) α)).support.sup
          fun a ↦ max (ksPsn a) (cnfCoeff (nadd ((omega0 : Ordinal.{u}) ^ ξ) α) a)) ≤ c := by
        refine Finset.sup_le fun a ha ↦ ?_
        have h1 : (omega0 : Ordinal.{u}) ^ ξ =
            (omega0 : Ordinal.{u}) ^ ξ * (Nat.cast 1 : Ordinal.{u}) := by simp
        rw [cnfCoeff_nadd, Finsupp.add_apply, h1, cnfCoeff_omega0_opow_mul_natCast]
        by_cases haξ : a = ξ
        · subst a; rw [Finsupp.single_eq_same]; have := cnfCoeff_le_ksPsn hα ξ; omega
        · rw [Finsupp.single_eq_of_ne haξ, zero_add]
          rw [cnfCoeff_nadd, h1, cnfCoeff_omega0_opow_mul_natCast] at ha
          rcases Finset.mem_union.mp (Finsupp.support_add ha) with hs | hα_s
          · rw [Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at hs
            exact (haξ hs).elim
          · have := ksPsn_le_of_mem_support hα hα_s; have := cnfCoeff_le_ksPsn hα a; omega
      omega
    have hnadd_lt_powc :
        nadd ((omega0 : Ordinal.{u}) ^ ξ) α < (omega0 : Ordinal.{u}) ^ (ksFundSeq γ₀ c) := by
      refine nadd_lt_omega0_opow (omega0_opow_lt_of_lt
        (ksFundSeq_strictMono_of_isSuccLimit hγ₀_eps hlim (by omega))) ?_
      obtain ⟨hle_ks, hiff⟩ := le_ksFundSeq_of_ksPsn_lt hα_lt (omega0_opow_lt_epsilon0 hγ₀_eps)
        (by omega : ksPsn α < c)
      rw [ksFundSeq_opow_limit hγ₀_eps hlim c] at hle_ks hiff
      refine lt_of_le_of_ne hle_ks fun heq ↦ ?_
      have h0_eq : cnfCoeff ((omega0 : Ordinal.{u}) ^ γ₀) 0 = cnfCoeff (α + 1) 0 := by
        rw [hiff.mp heq]
      have hpow_0 : cnfCoeff ((omega0 : Ordinal.{u}) ^ γ₀) 0 = 0 := by
        have h1 : (omega0 : Ordinal.{u}) ^ γ₀ =
            (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast 1 : Ordinal.{u}) := by simp
        rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.single_eq_of_ne hlim.pos.ne]
      have hsucc_0 : 1 ≤ cnfCoeff (α + 1) 0 := by
        rw [← nadd_one, cnfCoeff_nadd, Finsupp.add_apply, cnfCoeff_one, Finsupp.single_eq_same]
        omega
      omega
    have hstep_full : KSStep (δ + (omega0 : Ordinal.{u}) ^ (ksFundSeq γ₀ c)) (h c)
        (nadd (ksFundSeq β x) α) := by
      rw [hnadd_eq, ← cnfSeparated_iff_add_eq_nadd.mp
        (cnfSeparated_of_lt_omega0_opow hsep_δ_c hnadd_lt_powc)]
      exact KSStep.add_left hδ_eps (omega0_opow_lt_epsilon0 (ksFundSeq_lt_epsilon0 hγ₀_eps c))
        hsep_δ_c (ksStep_of_le_of_ksPsn_lt hnadd_lt_powc.le
          (omega0_opow_lt_epsilon0 (ksFundSeq_lt_epsilon0 hγ₀_eps c)) hpsn_nadd_lt_hhc)
    obtain ⟨w, hw_le_v, hw⟩ :=
      hardyLike_le_of_ksStep hmono hgt htarget_pos hsrc_pos hsrc_eps hstep_full hv_beta
    obtain ⟨u, hu_le_w, hu⟩ :=
      hardyLike_le_of_hardyLike_of_le hmono hgt hc_eq hcA htarget_pos htarget_eps hw
    exact ⟨u, hu_le_w.trans hw_le_v, hu⟩

private lemma hardyLike_add_one_step_lt_omega0_opow {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {α β : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0)
    (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0) (hsep : CNFSeparated β α)
    {x v : ℕ} (hx : 0 < x) (hv : hardyLike h A (β + α) x = some v)
    (hα_lt : α < (omega0 : Ordinal.{u}) ^ (shortCNFExp β)) :
    ∃ u ≤ v, hardyLike h A (nadd (ksFundSeq β x) α) (h x) = some u := by
  have hγ0 : shortCNFExp β ≠ 0 := by
    intro h0; rw [h0, opow_zero] at hα_lt; exact not_lt_of_ge (Order.one_le_iff_pos.mpr hα0) hα_lt
  by_cases hlim : Order.IsSuccLimit (shortCNFExp β)
  · exact hardyLike_add_one_step_limit_exp hmono hgt hα0 hα hβ0 hβ hsep hx hv hα_lt hlim
  · exact hardyLike_add_one_step_succ_exp hmono hgt hα0 hα hβ0 hβ hsep hx hv hα_lt hγ0 hlim

/-- One-step domination for the Hardy-like hierarchy on Cantor normal form separated ordinal
sums: if $0 < \alpha, \beta < \varepsilon_0$ satisfy $\beta \gg \alpha$, $x > 0$, and
$h_{\beta + \alpha}(x) = v$, then $h_{\{\beta\}(x) \oplus \alpha}(h(x)) = u$ for some
$u \le v$. -/
theorem hardyLike_add_one_step_of_cnfSeparated {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {α β : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0)
    (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0) (hsep : CNFSeparated β α)
    {x v : ℕ} (hx : 0 < x) (hv : hardyLike h A (β + α) x = some v) :
    ∃ u ≤ v, hardyLike h A (nadd (ksFundSeq β x) α) (h x) = some u := by
  set γ₀ := shortCNFExp β; set k := cnfCoeff α γ₀; set α₁ := cnfEval ((cnfCoeff α).erase γ₀)
  obtain ⟨hα₁_lt, hα_split⟩ := cnfSplitTop α γ₀ fun e he ↦ by
    rcases hsep with rfl | rfl | hsep0
    · exact (hα0.ne' rfl).elim
    · exact (hβ0.ne' rfl).elim
    · exact hsep0 γ₀ (shortCNFExp_mem_support hβ0) e he
  rcases eq_or_ne k 0 with hk0 | hk0
  · have hα_lt : α < (omega0 : Ordinal.{u}) ^ γ₀ := by
      rw [hα_split, show cnfCoeff α γ₀ = 0 from hk0]
      simp only [Nat.cast_zero, mul_zero, zero_add]; exact hα₁_lt
    exact hardyLike_add_one_step_lt_omega0_opow hmono hgt hα0 hα hβ0 hβ hsep hx hv hα_lt
  · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have htop_le : (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u}) ≤ α :=
      hα_split ▸ le_self_add
    have htop_eps := htop_le.trans_lt hα
    rcases eq_or_lt_of_le (zero_le (a := α₁)) with hα₁0 | hα₁_pos
    · have hα_eq : α = (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u}) := by
        rw [hα_split]; change _ + α₁ = _; rw [← hα₁0, add_zero]
      have hsum_pos : 0 < β + α := add_pos_of_nonneg_of_pos (zero_le (a := β)) hα0
      have hxA := mem_of_hardyLike_of_pos hsum_pos hv
      rw [hardyLike_of_pos_of_mem hsum_pos (add_lt_epsilon0 hβ hα) hxA,
        ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x, hα_eq,
        ksFundSeq_add_omega0_opow_mul_eq hβ0 hβ hk_pos htop_eps x, ← hα_eq] at hv
      exact ⟨v, le_rfl, hv⟩
    · set β' := β + (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u})
      have hsep_pow : CNFSeparated β ((omega0 : Ordinal.{u}) ^ γ₀) :=
        cnfSeparated_opow_right_iff.mpr (Or.inr fun _ he ↦ shortCNFExp_le_of_mem_support he)
      have hsep_βtop := cnfSeparated_omega0_opow_mul_natCast hsep_pow k
      have hβ'0 : 0 < β' := add_pos_of_pos_of_nonneg hβ0 (zero_le (a := _))
      have hβ'_eps := add_lt_epsilon0 hβ htop_eps
      have hα₁_eps : α₁ < epsilon.{u} 0 := hα₁_lt.trans
        (omega0_opow_lt_epsilon0 ((shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ).trans hβ))
      have hsep_β'_pow := cnfSeparated_add_omega0_opow_mul_self hsep_pow k
      have hsep' := cnfSeparated_of_lt_omega0_opow hsep_β'_pow hα₁_lt
      have hv' : hardyLike h A (β' + α₁) x = some v := by rwa [add_assoc, ← hα_split]
      have hstep_nadd : nadd (ksFundSeq β' x) α₁ = nadd (ksFundSeq β x) α := by
        have htop_pos : 0 < (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast k : Ordinal.{u}) :=
          mul_pos (opow_pos _ omega0_pos) ((Nat.cast_lt (α := Ordinal.{u})).mpr (by omega : 0 < k))
        have hsep_top_α₁ := cnfSeparated_of_lt_omega0_opow
          (cnfSeparated_omega0_opow_mul_self γ₀ k) hα₁_lt
        rw [ksFundSeq_of_cnfSeparated hβ htop_eps hsep_βtop htop_pos x,
          ksFundSeq_add_omega0_opow_mul_eq hβ0 hβ hk_pos htop_eps x,
          nadd_assoc, ← cnfSeparated_iff_add_eq_nadd.mp hsep_top_α₁, ← hα_split]
      have hexp_β' : shortCNFExp β' = γ₀ := by
        have heq_β' : (β + (omega0 : Ordinal.{u}) ^ γ₀ * (Nat.cast (k - 1) : Ordinal.{u})) +
            (omega0 : Ordinal.{u}) ^ γ₀ = β' := by
          dsimp only [β']; conv_rhs => rw [← Nat.sub_add_cancel hk_pos, Nat.cast_add,
            Nat.cast_one, mul_add_one, ← add_assoc]
        exact (shortCNF_unique
          (cnfSeparated_add_omega0_opow_mul_self hsep_pow (k - 1)) heq_β').2.symm
      obtain ⟨u, hu_le, hu⟩ := hardyLike_add_one_step_lt_omega0_opow hmono hgt
        hα₁_pos hα₁_eps hβ'0 hβ'_eps hsep' hx hv' (by rwa [hexp_β'])
      rw [hstep_nadd] at hu; exact ⟨u, hu_le, hu⟩

/-- Lemma `lem:split-cantor-normal-form` (`main.tex:437-439`) of Le Houérou–Patey:
for $\alpha, \beta < \varepsilon_0$, there exist $\alpha', \beta' < \varepsilon_0$ with
$\beta' \gg \alpha'$, $\beta \oplus \alpha = \beta' + \alpha'$, and
$\{\beta\}(x) \oplus \alpha = \{\beta'\}(x) \oplus \alpha'$ for all $x \in \mathbb{N}$. -/
theorem split_cantor_normal_form {α β : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hβ : β < epsilon.{u} 0) :
    ∃ α' β' : Ordinal.{u},
      α' < epsilon.{u} 0 ∧ β' < epsilon.{u} 0 ∧
      CNFSeparated β' α' ∧
      nadd β α = β' + α' ∧
      (0 < β → 0 < β') ∧
      ∀ x : ℕ, nadd (ksFundSeq β x) α = nadd (ksFundSeq β' x) α' :=
  exists_split_nadd hα hβ

/-- Optimal growth of the Hardy-like hierarchy (`thm:pigeonhole-one-step-not-ll`,
`main.tex:450-452`): for all $\alpha < \varepsilon_0$, $0 < \beta < \varepsilon_0$, and $x > 0$,
if $h_{\beta \oplus \alpha}(x) = v$, then $h_{\{\beta\}(x) \oplus \alpha}(h(x)) = u$ for some
$u \le v$. -/
theorem hardyLike_nadd_one_step {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {α β : Ordinal.{u}} (hα : α < epsilon.{u} 0) (hβ0 : 0 < β) (hβ : β < epsilon.{u} 0)
    {x v : ℕ} (hx : 0 < x) (hv : hardyLike h A (nadd β α) x = some v) :
    ∃ u ≤ v, hardyLike h A (nadd (ksFundSeq β x) α) (h x) = some u := by
  obtain ⟨α', β', hα', hβ', hsep, hnadd_eq, hβ'_pos, hstep_eq⟩ := exists_split_nadd hα hβ
  rw [hnadd_eq] at hv; rw [hstep_eq x]
  rcases eq_or_lt_of_le (zero_le (a := α')) with rfl | hα'0
  · rw [add_zero] at hv; rw [nadd_zero]
    have hxA := mem_of_hardyLike_of_pos (hβ'_pos hβ0) hv
    rw [hardyLike_of_pos_of_mem (hβ'_pos hβ0) hβ' hxA] at hv; exact ⟨v, le_rfl, hv⟩
  · exact hardyLike_add_one_step_of_cnfSeparated hmono hgt hα'0 hα' (hβ'_pos hβ0) hβ' hsep hx hv

end OneStepPigeonhole

end Papers.arxiv_2602_08778
