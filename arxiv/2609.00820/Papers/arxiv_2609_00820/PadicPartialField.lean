module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Band.Hyperring
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Units
public import Papers.arxiv_2609_00820.PartialField

/-!
# A Reconstructible $p$-adic Idyll Not Arising from Any Hyperfield

This module formalizes Example `\label{ex:nonhyperfield}` in Section 3.3 of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

- **Principal units (`padicOneAddPowSubgroup`, `padicOneAddPSubgroup`, `padicOneAddPFiltration`)**:
  $1 + p\mathbb{Z}_p \xrightarrow{\simeq}
  \varprojlim_{n \ge 1} (1 + p\mathbb{Z}_p)/(1 + p^n\mathbb{Z}_p)$
  (`padicOneAddPFiltration_bijective_canonicalHom`, `padicOneAddPLimitMulEquiv`).
- **The $p$-adic partial-field idyll (`padicPartialGroup`, `padicPartialBand`,
  `padicPrincipalFiltration`)**: for $G = p^{\mathbb{Z}} \cdot \{\pm 1\} \cdot (1 + p\mathbb{Z}_p)$
  and $p > 2$, $G \simeq p^{\mathbb{Z}} \times \{\pm 1\} \times (1 + p\mathbb{Z}_p)$ as
  topological groups (`padicPartialGroupMulEquiv`, `padicPartialGroupContinuousMulEquiv`),
  $G \xrightarrow{\simeq} \varprojlim_n G/U_n$ (`padicPrincipalFiltration_bijective_canonicalHom`),
  the filtration topology coincides with the subspace topology from $\mathbb{Q}_p$
  (`padicPrincipalFiltration_topology_eq_induced`), and `padicPartialBandKrasnerEquiv` gives
  $B_G \xrightarrow{\simeq} \varprojlim_n B_G / U_n$.
- **Non-hyperfield separation**: for $p > 3$, $(2 : \mathbb{Q}_p) \notin B_G$
  (`two_notMem_padicPartialSubband`), so `padicPartialBand p` does not arise from any commutative
  Krasner hyperring or hyperfield (`padicPartialBand_isEmpty_bandEquiv_hyperring`,
  `padicPartialBand_isEmpty_bandEquiv_hyperfield`,
  `padicPartialBand_reconstructible_and_not_hyperfield`), with sharpness at $p = 2, 3$ and a
  concrete witness at $p = 5$.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - `\label{ex:nonhyperfield}`: `padicOneAddPowSubgroup`, `padicOneAddPSubgroup`,
    `padicOneAddPFiltration`, `padicOneAddPFiltration_bijective_canonicalHom`,
    `padicOneAddPLimitMulEquiv`, `padicPartialGroup`, `padicPartialBand`,
    `padicPrincipalFiltration`, `padicPartialGroupMulEquiv`,
    `padicPartialGroupContinuousMulEquiv`,
    `padicPrincipalFiltration_bijective_canonicalHom`,
    `padicPrincipalFiltration_topology_eq_induced`, `padicPrincipalFiltration_hasBasis_nhds_one`,
    `padicPartialBandKrasnerEquiv`, `two_notMem_padicPartialSubband`,
    `padicPartialBand_isEmpty_bandEquiv_hyperring`,
    `padicPartialBand_isEmpty_bandEquiv_hyperfield`,
    `padicPartialBand_reconstructible_and_not_hyperfield`,
    `two_mem_padicPartialSubband_two`, `two_mem_padicPartialSubband_three`,
    `exists_five_adic_reconstructible_idyll_not_hyperfield`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00820

open scoped Band Topology

universe w

/-! ### Principal Unit Subgroups $1 + p^n \mathbb{Z}_p$ and Completeness -/

section PrincipalUnits
variable (p : ℕ) [Fact p.Prime]

private lemma padic_zpow_neg_antitone {m n : ℕ} (hmn : m ≤ n) :
    (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
  zpow_le_zpow_right₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le)
    (neg_le_neg (Nat.cast_le.mpr hmn))

private lemma padic_exists_one_add_pow_mul_iff_norm {x : ℚ_[p]} {n : ℕ} :
    (∃ z : ℤ_[p], x = 1 + (p : ℚ_[p]) ^ n * (z : ℚ_[p])) ↔ ‖x - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    rw [add_sub_cancel_left, norm_mul, Padic.norm_p_pow, PadicInt.norm_coe]
    have hpos : 0 ≤ (p : ℝ) ^ (-(n : ℤ)) := zpow_nonneg (Nat.cast_nonneg p) (-(n : ℤ))
    exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) hpos).trans_eq (mul_one _)
  · have hp_pow : (p : ℚ_[p]) ^ n ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hr_pos : 0 < (p : ℝ) ^ (-(n : ℤ)) :=
      zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (-(n : ℤ))
    have hy : ‖(x - 1) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [norm_div, Padic.norm_p_pow]; exact div_le_one_of_le₀ h hr_pos.le
    refine ⟨⟨(x - 1) / (p : ℚ_[p]) ^ n, hy⟩, ?_⟩
    change x = 1 + (p : ℚ_[p]) ^ n * ((x - 1) / (p : ℚ_[p]) ^ n)
    rw [mul_div_cancel₀ _ hp_pow, add_sub_cancel]

private lemma padic_norm_eq_one_of_norm_sub_one_le_pow {x : ℚ_[p]} {n : ℕ} (hn : 1 ≤ n)
    (h : ‖x - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ))) : ‖x‖ = 1 := by
  have h1p : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hlt : ‖x - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact h.trans_lt (zpow_lt_one_of_neg₀ h1p (neg_lt_zero.mpr (Nat.cast_pos.mpr hn)))
  exact (Padic.norm_eq_of_norm_sub_lt_right hlt).trans norm_one

private lemma padic_norm_sub_one_mul_le {x y : ℚ_[p]} {r : ℝ} (hr1 : r ≤ 1)
    (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) : ‖x * y - 1‖ ≤ r := by
  have hhr : 0 ≤ r := (norm_nonneg (x - 1)).trans hx
  have hid : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by ring
  rw [hid]
  refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le hx hy))
    ?_)
  rw [norm_mul]
  exact (mul_le_mul hx hy (norm_nonneg _) hhr).trans (mul_le_of_le_one_right hhr hr1)

private lemma padic_norm_inv_sub_one_eq {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) :
    ‖((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) - 1‖ = ‖(u : ℚ_[p]) - 1‖ := by
  have hid : ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) - 1 = ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (1 - (u : ℚ_[p])) := by
    rw [mul_sub, mul_one, Units.inv_mul]
  rw [hid, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hu, inv_one, one_mul, norm_sub_rev]

/-- Higher principal unit subgroup $1 + p^n \mathbb{Z}_p \subseteq \mathbb{Q}_p^\times$ for
`1 ≤ n`. -/
def padicOneAddPowSubgroup (n : ℕ) (hn : 1 ≤ n) : Subgroup ℚ_[p]ˣ where
  carrier := {u : ℚ_[p]ˣ | ∃ z : ℤ_[p], (u : ℚ_[p]) = 1 + (p : ℚ_[p]) ^ n * (z : ℚ_[p])}
  one_mem' := ⟨0, by simp⟩
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, padic_exists_one_add_pow_mul_iff_norm p] at hu hv ⊢
    have hr1 : (p : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      simpa using padic_zpow_neg_antitone p (Nat.zero_le n)
    rw [Units.val_mul]; exact padic_norm_sub_one_mul_le p hr1 hu hv
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, padic_exists_one_add_pow_mul_iff_norm p] at hu ⊢
    rwa [padic_norm_inv_sub_one_eq p (padic_norm_eq_one_of_norm_sub_one_le_pow p hn hu)]

/-- Membership characterization for `padicOneAddPowSubgroup`. -/
@[simp, grind =] theorem mem_padicOneAddPowSubgroup_iff {n : ℕ} {hn : 1 ≤ n} {u : ℚ_[p]ˣ} :
    u ∈ padicOneAddPowSubgroup p n hn ↔
      ∃ z : ℤ_[p], (u : ℚ_[p]) = 1 + (p : ℚ_[p]) ^ n * (z : ℚ_[p]) := by rfl

/-- Norm characterization for membership in `padicOneAddPowSubgroup`. -/
theorem mem_padicOneAddPowSubgroup_iff_norm {n : ℕ} {hn : 1 ≤ n} {u : ℚ_[p]ˣ} :
    u ∈ padicOneAddPowSubgroup p n hn ↔ ‖(u : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
  padic_exists_one_add_pow_mul_iff_norm p

/-- First principal unit subgroup $1 + p \mathbb{Z}_p \subseteq \mathbb{Q}_p^\times$. -/
noncomputable def padicOneAddPSubgroup : Subgroup ℚ_[p]ˣ :=
  (padicOneAddPowSubgroup p 1 le_rfl).copy
    {u : ℚ_[p]ˣ | ∃ z : ℤ_[p], (u : ℚ_[p]) = 1 + (p : ℚ_[p]) * (z : ℚ_[p])} <| by
    ext u; simp [pow_one]

/-- Carrier unfolding lemma for `padicOneAddPSubgroup`. -/
lemma padicOneAddPSubgroup_def :
    (padicOneAddPSubgroup p : Set ℚ_[p]ˣ) =
      {u : ℚ_[p]ˣ | ∃ z : ℤ_[p], (u : ℚ_[p]) = 1 + (p : ℚ_[p]) * (z : ℚ_[p])} := by rfl

/-- Membership characterization for `padicOneAddPSubgroup`. -/
@[simp, grind =] theorem mem_padicOneAddPSubgroup_iff {u : ℚ_[p]ˣ} :
    u ∈ padicOneAddPSubgroup p ↔
      ∃ z : ℤ_[p], (u : ℚ_[p]) = 1 + (p : ℚ_[p]) * (z : ℚ_[p]) := by rfl

/-- Identification `padicOneAddPSubgroup p = padicOneAddPowSubgroup p 1 le_rfl`. -/
theorem padicOneAddPSubgroup_eq_pow_one :
    padicOneAddPSubgroup p = padicOneAddPowSubgroup p 1 le_rfl := by
  ext u; simp [pow_one]

/-- Norm characterization for membership in `padicOneAddPSubgroup`. -/
theorem mem_padicOneAddPSubgroup_iff_norm {u : ℚ_[p]ˣ} :
    u ∈ padicOneAddPSubgroup p ↔ ‖(u : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  rw [padicOneAddPSubgroup_eq_pow_one, mem_padicOneAddPowSubgroup_iff_norm]; rfl

/-- Every element of `padicOneAddPSubgroup p` has $p$-adic norm `1`. -/
theorem norm_val_of_mem_padicOneAddPSubgroup {u : ℚ_[p]ˣ} (hu : u ∈ padicOneAddPSubgroup p) :
    ‖(u : ℚ_[p])‖ = 1 :=
  padic_norm_eq_one_of_norm_sub_one_le_pow p le_rfl ((mem_padicOneAddPSubgroup_iff_norm p).mp hu)

/-- For any $z \in \mathbb{Z}_p$, $1 + pz \ne 0$ in $\mathbb{Q}_p$. -/
lemma one_add_padic_mul_ne_zero (z : ℤ_[p]) : (1 + (p : ℚ_[p]) * (z : ℚ_[p])) ≠ 0 := by
  have hnorm : ‖1 + (p : ℚ_[p]) * (z : ℚ_[p])‖ = 1 :=
    padic_norm_eq_one_of_norm_sub_one_le_pow p le_rfl
      ((padic_exists_one_add_pow_mul_iff_norm p (n := 1)).mp ⟨z, by rw [pow_one]⟩)
  intro h0; simp [h0] at hnorm

/-- Construct an element of `padicOneAddPSubgroup p` from `z : ℤ_[p]` via `1 + p * z`. -/
noncomputable def mkPadicOneAddP (z : ℤ_[p]) : padicOneAddPSubgroup p :=
  ⟨Units.mk0 (1 + (p : ℚ_[p]) * (z : ℚ_[p])) (one_add_padic_mul_ne_zero p z), ⟨z, rfl⟩⟩

/-- Underlying $\mathbb{Q}_p$ value of `mkPadicOneAddP p z`. -/
@[simp, grind =] lemma val_coe_mkPadicOneAddP (z : ℤ_[p]) :
    (((mkPadicOneAddP p z : padicOneAddPSubgroup p) : ℚ_[p]ˣ) : ℚ_[p]) =
      1 + (p : ℚ_[p]) * (z : ℚ_[p]) := by rfl

/-- Principal-unit filtration $(1 + p^n \mathbb{Z}_p)_{n \ge 1}$ on $1 + p \mathbb{Z}_p$. -/
noncomputable def padicOneAddPFiltration :
    GroupFiltration (padicOneAddPSubgroup p) {n : ℕ // 1 ≤ n} where
  subgroup n := (padicOneAddPowSubgroup p n.1 n.2).comap (padicOneAddPSubgroup p).subtype
  antitone' _ _ hmn _ hu := by
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, mem_padicOneAddPowSubgroup_iff_norm] at hu ⊢
    exact hu.trans (padic_zpow_neg_antitone p hmn)

/-- Membership characterization for `padicOneAddPFiltration`. -/
@[simp, grind =] lemma mem_padicOneAddPFiltration_iff {n : {n : ℕ // 1 ≤ n}}
    {u : padicOneAddPSubgroup p} :
    u ∈ padicOneAddPFiltration p n ↔
      ∃ z : ℤ_[p], ((u.1 : ℚ_[p]ˣ) : ℚ_[p]) = 1 + (p : ℚ_[p]) ^ n.1 * (z : ℚ_[p]) := by rfl

/-- Norm characterization for membership in `padicOneAddPFiltration`. -/
lemma mem_padicOneAddPFiltration_iff_norm {n : {n : ℕ // 1 ≤ n}} {u : padicOneAddPSubgroup p} :
    u ∈ padicOneAddPFiltration p n ↔
      ‖((u.1 : ℚ_[p]ˣ) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n.1 : ℤ)) :=
  mem_padicOneAddPowSubgroup_iff_norm p (hn := n.2)

/-- Completeness of $1 + p \mathbb{Z}_p$ with respect to $(1 + p^n \mathbb{Z}_p)_{n \ge 1}$: the
canonical homomorphism
$1 + p\mathbb{Z}_p \to \varprojlim_{n \ge 1} (1 + p\mathbb{Z}_p)/(1 + p^n\mathbb{Z}_p)$ is
bijective. -/
theorem padicOneAddPFiltration_bijective_canonicalHom :
    Function.Bijective (padicOneAddPFiltration p).canonicalHom := by
  refine ⟨(padicOneAddPFiltration p).injective_canonicalHom_iff.mpr ?_, fun ξ ↦ ?_⟩
  · rw [eq_bot_iff]; intro u hu; rw [Subgroup.mem_bot]; by_contra hu1
    have hne : ((u.1 : ℚ_[p]ˣ) : ℚ_[p]) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hu1 (Subtype.ext (Units.ext h))
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hne)
    have hmem := (mem_padicOneAddPFiltration_iff_norm p).mp
      (Subgroup.mem_iInf.mp hu ⟨k + 1, Nat.le_add_left 1 k⟩)
    exact not_lt_of_ge (hmem.trans (padic_zpow_neg_antitone p (Nat.le_succ k))) hk
  · choose u hu using fun n : {n : ℕ // 1 ≤ n} ↦ QuotientGroup.mk_surjective (ξ n)
    have hdiff : ∀ {m n : {n : ℕ // 1 ≤ n}}, m ≤ n →
        ‖((u n : ℚ_[p]ˣ) : ℚ_[p]) - ((u m : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m.1 : ℤ)) := by
      intro m n hmn
      have htr : GroupQuotient.mapInclusion ((padicOneAddPFiltration p).antitone hmn)
          (QuotientGroup.mk (u n)) = QuotientGroup.mk (u m) := by rw [hu n, hu m]; exact ξ.2 hmn
      rw [GroupQuotient.mapInclusion_mk, QuotientGroup.eq] at htr
      have hinv : (u m)⁻¹ * u n ∈ padicOneAddPFiltration p m := by
        simpa using (padicOneAddPFiltration p m).inv_mem htr
      rw [mem_padicOneAddPFiltration_iff_norm] at hinv
      have hnorm_m : ‖((u m : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 :=
        norm_val_of_mem_padicOneAddPSubgroup p (u m).2
      have hid : ((u n : ℚ_[p]ˣ) : ℚ_[p]) - ((u m : ℚ_[p]ˣ) : ℚ_[p]) =
          ((u m : ℚ_[p]ˣ) : ℚ_[p]) * ((((u m)⁻¹ * u n : _) : ℚ_[p]ˣ) : ℚ_[p]) -
            ((u m : ℚ_[p]ˣ) : ℚ_[p]) * 1 := by
        congr 1
        · change _ = ((u m : ℚ_[p]ˣ) : ℚ_[p]) * (((u m : ℚ_[p]ˣ)⁻¹ : ℚ_[p]ˣ) * (u n : ℚ_[p]ˣ))
          rw [← mul_assoc, Units.mul_inv, one_mul]
        · rw [mul_one]
      rwa [hid, ← mul_sub, norm_mul, hnorm_m, one_mul]
    let seq : ℕ → ℚ_[p] := fun k ↦ ((u ⟨k + 1, Nat.le_add_left 1 k⟩ : ℚ_[p]ˣ) : ℚ_[p])
    have hcau : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
      refine ⟨N, fun a ha b hb ↦ ?_⟩
      wlog hab : a ≤ b generalizing a b
      · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
      have hstep := hdiff (m := ⟨a + 1, Nat.le_add_left 1 a⟩) (n := ⟨b + 1, Nat.le_add_left 1 b⟩)
        (Nat.add_le_add_right hab 1)
      rw [dist_eq_norm, norm_sub_rev]
      exact (hstep.trans (padic_zpow_neg_antitone p (ha.trans (Nat.le_succ a)))).trans_lt hN
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
    have hx_sub_one : ‖x - 1‖ ≤ (p : ℝ) ^ (-1 : ℤ) :=
      le_of_tendsto ((hx.sub_const 1).norm) <| Filter.Eventually.of_forall fun k ↦
        (mem_padicOneAddPSubgroup_iff_norm p).mp (u ⟨k + 1, Nat.le_add_left 1 k⟩).2
    have hx_norm : ‖x‖ = 1 := padic_norm_eq_one_of_norm_sub_one_le_pow p le_rfl hx_sub_one
    let u_lim : padicOneAddPSubgroup p :=
      ⟨Units.mk0 x (fun h0 ↦ by simp [h0] at hx_norm),
        (mem_padicOneAddPSubgroup_iff_norm p).mpr hx_sub_one⟩
    refine ⟨u_lim, GroupFiltration.QuotientLimit.ext fun m ↦ ?_⟩
    rw [GroupFiltration.canonicalHom_apply, ← hu m, QuotientGroup.eq]
    have hlim_m : ‖x - ((u m : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m.1 : ℤ)) :=
      le_of_tendsto ((hx.sub_const _).norm) <| Filter.eventually_atTop.mpr ⟨m.1, fun k hk ↦
        hdiff (m := m) (n := ⟨k + 1, Nat.le_add_left 1 k⟩) (hk.trans (Nat.le_succ k))⟩
    have hnorm_m : ‖((u m : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 :=
      norm_val_of_mem_padicOneAddPSubgroup p (u m).2
    suffices hmem_fwd : (u m)⁻¹ * u_lim ∈ padicOneAddPFiltration p m by
      simpa using (padicOneAddPFiltration p m).inv_mem hmem_fwd
    rw [mem_padicOneAddPFiltration_iff_norm]
    have hid : ((((u m)⁻¹ * u_lim : _) : ℚ_[p]ˣ) : ℚ_[p]) - 1 =
        (((u m : ℚ_[p]ˣ)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (x - ((u m : ℚ_[p]ˣ) : ℚ_[p])) := by
      change (((u m : ℚ_[p]ˣ)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x - 1 = _
      rw [mul_sub, Units.inv_mul]
    rwa [hid, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hnorm_m, inv_one, one_mul]

/-- Canonical multiplicative isomorphism
$1 + p\mathbb{Z}_p \simeq^* \varprojlim_{n \ge 1} (1 + p\mathbb{Z}_p)/(1 + p^n\mathbb{Z}_p)$. -/
noncomputable def padicOneAddPLimitMulEquiv :
    padicOneAddPSubgroup p ≃* (padicOneAddPFiltration p).QuotientLimit :=
  MulEquiv.ofBijective (padicOneAddPFiltration p).canonicalHom
    (padicOneAddPFiltration_bijective_canonicalHom p)

/-- Forward evaluation of `padicOneAddPLimitMulEquiv`. -/
@[simp, grind =] lemma padicOneAddPLimitMulEquiv_apply (u : padicOneAddPSubgroup p) :
    padicOneAddPLimitMulEquiv p u = (padicOneAddPFiltration p).canonicalHom u := by rfl

end PrincipalUnits

/-! ### The Subgroup $G = p^{\mathbb{Z}} \cdot \{\pm 1\} \cdot (1 + p\mathbb{Z}_p)$ and $B_G$ -/

section PartialGroupAndFiltration
variable (p : ℕ) [Fact p.Prime]

/-- Canonical homomorphism $(p^{\mathbb{Z}} \times \{\pm 1\} \times (1 + p\mathbb{Z}_p)) \to^*
\mathbb{Q}_p^\times$ sending $(k, \varepsilon, v) \mapsto p^k \cdot \varepsilon \cdot v$. -/
noncomputable def padicPartialAmbientHom :
    (Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) →* ℚ_[p]ˣ where
  toFun x :=
    Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ^ x.1.toAdd *
      Units.map (Int.castRingHom ℚ_[p]).toMonoidHom x.2.1 * x.2.2.1
  map_one' := by simp
  map_mul' x y := by
    ext
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, map_mul, Subgroup.coe_mul,
      Units.val_mul]
    ring

/-- Underlying $\mathbb{Q}_p$ value of `padicPartialAmbientHom`. -/
@[simp, grind =] lemma val_padicPartialAmbientHom
    (x : Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) :
    (padicPartialAmbientHom p x : ℚ_[p]) =
      (p : ℚ_[p]) ^ x.1.toAdd * ((x.2.1 : ℤ) : ℚ_[p]) * ((x.2.2 : ℚ_[p]ˣ) : ℚ_[p]) := by
  simp [padicPartialAmbientHom]

/-- The multiplicative subgroup
$G = p^{\mathbb{Z}} \cdot \{\pm 1\} \cdot (1 + p\mathbb{Z}_p) \subseteq \mathbb{Q}_p^\times$. -/
noncomputable def padicPartialGroup : Subgroup ℚ_[p]ˣ :=
  (padicPartialAmbientHom p).range.copy
    {u : ℚ_[p]ˣ | ∃ (k : ℤ) (ε : ℤˣ) (z : ℤ_[p]),
      (u : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((ε : ℤ) : ℚ_[p]) * (1 + (p : ℚ_[p]) * (z : ℚ_[p]))} <| by
    ext u
    refine ⟨fun ⟨k, ε, z, hu⟩ ↦ ⟨(Multiplicative.ofAdd k, ε, mkPadicOneAddP p z),
      Units.ext <| by rw [val_padicPartialAmbientHom, toAdd_ofAdd, val_coe_mkPadicOneAddP, hu]⟩,
      ?_⟩
    rintro ⟨⟨k, ε, v⟩, rfl⟩
    obtain ⟨z, hz⟩ := v.2
    exact ⟨k.toAdd, ε, z, by rw [val_padicPartialAmbientHom, hz]⟩

/-- Carrier unfolding lemma for `padicPartialGroup`. -/
lemma padicPartialGroup_def :
    (padicPartialGroup p : Set ℚ_[p]ˣ) =
      {u : ℚ_[p]ˣ | ∃ (k : ℤ) (ε : ℤˣ) (z : ℤ_[p]),
        (u : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((ε : ℤ) : ℚ_[p]) * (1 + (p : ℚ_[p]) * (z : ℚ_[p]))} := by
  rfl

/-- Membership characterization for `padicPartialGroup`. -/
@[simp, grind =] theorem mem_padicPartialGroup_iff {u : ℚ_[p]ˣ} :
    u ∈ padicPartialGroup p ↔ ∃ (k : ℤ) (ε : ℤˣ) (z : ℤ_[p]),
      (u : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((ε : ℤ) : ℚ_[p]) * (1 + (p : ℚ_[p]) * (z : ℚ_[p])) := by
  rfl

/-- `-1` belongs to `padicPartialGroup p` ($-1 = p^0 \cdot (-1) \cdot (1 + p \cdot 0)$). -/
theorem neg_one_mem_padicPartialGroup : (-1 : ℚ_[p]ˣ) ∈ padicPartialGroup p :=
  ⟨0, -1, 0, by simp⟩

/-- Inclusion `padicOneAddPowSubgroup p n hn ≤ padicPartialGroup p` for every `n ≥ 1`. -/
theorem padicOneAddPowSubgroup_le_padicPartialGroup (n : ℕ) (hn : 1 ≤ n) :
    padicOneAddPowSubgroup p n hn ≤ padicPartialGroup p := by
  rintro u ⟨z, hu⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨0, 1, (p : ℤ_[p]) ^ m * z, ?_⟩
  rw [hu, zpow_zero, Units.val_one, Int.cast_one, one_mul, one_mul]
  push_cast; rw [pow_add, pow_one, mul_assoc]

/-- Inclusion `padicOneAddPSubgroup p ≤ padicPartialGroup p`. -/
theorem padicOneAddPSubgroup_le_padicPartialGroup :
    padicOneAddPSubgroup p ≤ padicPartialGroup p := by
  rw [padicOneAddPSubgroup_eq_pow_one]
  exact padicOneAddPowSubgroup_le_padicPartialGroup p 1 le_rfl

/-- The $p$-adic partial-field band $B_G = G \cup \{0\} \subseteq \mathbb{Q}_p$, which is an
idyll (`Band.IsIdyll`) via `instIsIdyllPartialFieldBand`. -/
abbrev padicPartialBand : Type :=
  PartialFieldBand (padicPartialGroup p) (neg_one_mem_padicPartialGroup p)

/-- Principal-unit filtration $\mathcal{U} = (1 + p^n \mathbb{Z}_p)_{n \ge 1}$ on
`padicPartialGroup p`. -/
noncomputable def padicPrincipalFiltration :
    GroupFiltration (padicPartialGroup p) {n : ℕ // 1 ≤ n} where
  subgroup n := (padicOneAddPowSubgroup p n.1 n.2).comap (padicPartialGroup p).subtype
  antitone' _ _ hmn _ hu := by
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, mem_padicOneAddPowSubgroup_iff_norm] at hu ⊢
    exact hu.trans (padic_zpow_neg_antitone p hmn)

/-- Carrier unfolding lemma for `padicPrincipalFiltration`. -/
lemma padicPrincipalFiltration_def (n : {n : ℕ // 1 ≤ n}) :
    (padicPrincipalFiltration p n : Set (padicPartialGroup p)) =
      {g : padicPartialGroup p |
        ∃ z : ℤ_[p], ((g.1 : ℚ_[p]ˣ) : ℚ_[p]) = 1 + (p : ℚ_[p]) ^ n.1 * (z : ℚ_[p])} := by rfl

/-- Membership characterization for `padicPrincipalFiltration`. -/
@[simp, grind =] theorem mem_padicPrincipalFiltration_iff {n : {n : ℕ // 1 ≤ n}}
    {g : padicPartialGroup p} :
    g ∈ padicPrincipalFiltration p n ↔
      ∃ z : ℤ_[p], ((g.1 : ℚ_[p]ˣ) : ℚ_[p]) = 1 + (p : ℚ_[p]) ^ n.1 * (z : ℚ_[p]) := by rfl

/-- Norm characterization for membership in `padicPrincipalFiltration`. -/
theorem mem_padicPrincipalFiltration_iff_norm {n : {n : ℕ // 1 ≤ n}} {g : padicPartialGroup p} :
    g ∈ padicPrincipalFiltration p n ↔
      ‖((g.1 : ℚ_[p]ˣ) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n.1 : ℤ)) :=
  padic_exists_one_add_pow_mul_iff_norm p

/-- Surjective multiplication homomorphism
$(p^{\mathbb{Z}} \times \{\pm 1\} \times (1 + p\mathbb{Z}_p)) \to^* G$ into `padicPartialGroup p`.
-/
noncomputable def padicPartialGroupHom :
    (Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) →* padicPartialGroup p where
  toFun x := ⟨padicPartialAmbientHom p x, by
    obtain ⟨z, hz⟩ := x.2.2.2
    exact ⟨x.1.toAdd, x.2.1, z, by rw [val_padicPartialAmbientHom, hz]⟩⟩
  map_one' := Subtype.ext (map_one (padicPartialAmbientHom p))
  map_mul' x y := Subtype.ext (map_mul (padicPartialAmbientHom p) x y)

/-- Underlying $\mathbb{Q}_p$ value of `padicPartialGroupHom`. -/
@[simp, grind =] lemma val_coe_padicPartialGroupHom
    (x : Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) :
    (((padicPartialGroupHom p x : padicPartialGroup p) : ℚ_[p]ˣ) : ℚ_[p]) =
      (p : ℚ_[p]) ^ x.1.toAdd * ((x.2.1 : ℤ) : ℚ_[p]) * ((x.2.2 : ℚ_[p]ˣ) : ℚ_[p]) :=
  val_padicPartialAmbientHom p x

/-- `padicPartialGroupHom p` is surjective onto `padicPartialGroup p`. -/
theorem padicPartialGroupHom_surjective : Function.Surjective (padicPartialGroupHom p) := by
  rintro ⟨u, k, ε, z, hu⟩
  refine ⟨(Multiplicative.ofAdd k, ε, mkPadicOneAddP p z), Subtype.ext (Units.ext ?_)⟩
  rw [val_coe_padicPartialGroupHom, toAdd_ofAdd, val_coe_mkPadicOneAddP, hu]

private lemma norm_intUnits_cast (ε : ℤˣ) : ‖((ε : ℤ) : ℚ_[p])‖ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private lemma padic_exp_eq_zero_of_norm_one {x : ℚ_[p]} {k : ℤ} {ε : ℤˣ} {z : ℤ_[p]}
    (hx : ‖x‖ = 1) (heq : x = (p : ℚ_[p]) ^ k * ((ε : ℤ) : ℚ_[p]) * (1 + (p : ℚ_[p]) * z)) :
    k = 0 := by
  have hnorm1pz : ‖1 + (p : ℚ_[p]) * (z : ℚ_[p])‖ = 1 :=
    norm_val_of_mem_padicOneAddPSubgroup p (mkPadicOneAddP p z).2
  have hnorm_eq : (p : ℝ) ^ (0 : ℤ) = (p : ℝ) ^ (-k) := by
    have h := congrArg (fun q : ℚ_[p] ↦ ‖q‖) heq
    rwa [hx, norm_mul, norm_mul, Padic.norm_p_zpow, norm_intUnits_cast p ε, hnorm1pz,
      mul_one, mul_one, ← zpow_zero (p : ℝ)] at h
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne_one : (p : ℝ) ≠ 1 := Nat.cast_ne_one.mpr (Fact.out : p.Prime).ne_one
  exact neg_eq_zero.mp ((zpow_right_inj₀ hp_pos hp_ne_one).mp hnorm_eq).symm

/-- For every odd prime (`2 < p`), each element of `padicPartialGroup p` decomposes uniquely as
$p^k \cdot \varepsilon \cdot v$ with $k \in \mathbb{Z}$, $\varepsilon \in \{\pm 1\}$, and
$v \in 1 + p\mathbb{Z}_p$, yielding the explicit group isomorphism
`(Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) ≃* padicPartialGroup p`. -/
noncomputable def padicPartialGroupMulEquiv (hp : 2 < p) :
    (Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) ≃* padicPartialGroup p :=
  MulEquiv.ofBijective (padicPartialGroupHom p) <| by
    refine ⟨(MonoidHom.ker_eq_bot_iff (padicPartialGroupHom p)).mp ?_,
      padicPartialGroupHom_surjective p⟩
    rw [eq_bot_iff]
    rintro ⟨k, ε, v⟩ hmem
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff, val_coe_padicPartialGroupHom,
      Subgroup.coe_one, Units.val_one] at hmem
    obtain ⟨z, hz⟩ := v.2
    rw [hz] at hmem
    have hk0 : k.toAdd = 0 := padic_exp_eq_zero_of_norm_one p norm_one hmem.symm
    have hk1 : k = 1 := toAdd_eq_zero.mp hk0
    rw [hk0, zpow_zero, one_mul] at hmem
    have hint : ((ε : ℤ) : ℤ_[p]) * (1 + (p : ℤ_[p]) * z) = 1 :=
      PadicInt.coe_inj.mp (by simpa using hmem)
    have hmod := congrArg (PadicInt.toZMod (p := p)) hint
    rw [map_mul, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero, mul_one] at hmod
    have hε1 : ε = 1 := by
      rcases Int.units_eq_one_or ε with hε | hε
      · exact hε
      · exfalso
        rw [hε, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one] at hmod
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by
          calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_cast
            _ = (-1 : ZMod p) + 1 := by rw [hmod]
            _ = 0 := neg_add_cancel 1
        exact not_lt_of_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20)) hp
    subst hε1
    rw [Units.val_one, Int.cast_one, one_mul, ← hz] at hmem
    have hv1 : v = 1 := Subtype.ext (Units.ext hmem)
    subst hv1 hk1
    exact Subgroup.one_mem ⊥

/-- Underlying $\mathbb{Q}_p$ value of `padicPartialGroupMulEquiv`. -/
@[simp, grind =] theorem val_coe_padicPartialGroupMulEquiv (hp : 2 < p)
    (x : Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) :
    (((padicPartialGroupMulEquiv p hp x : padicPartialGroup p) : ℚ_[p]ˣ) : ℚ_[p]) =
      (p : ℚ_[p]) ^ x.1.toAdd * ((x.2.1 : ℤ) : ℚ_[p]) * ((x.2.2 : ℚ_[p]ˣ) : ℚ_[p]) :=
  val_padicPartialAmbientHom p x

/-- Under `padicPartialGroupMulEquiv p hp` (`2 < p`), a triple `(k, ε, v)` maps into
`padicPrincipalFiltration p n` iff `k = 1`, `ε = 1`, and `v ∈ padicOneAddPFiltration p n`. -/
theorem padicPartialGroupMulEquiv_mem_filtration_iff (hp : 2 < p) (n : {n : ℕ // 1 ≤ n})
    (x : Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) :
    padicPartialGroupMulEquiv p hp x ∈ padicPrincipalFiltration p n ↔
      x.1 = 1 ∧ x.2.1 = 1 ∧ x.2.2 ∈ padicOneAddPFiltration p n := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hmemP : (padicPartialGroupMulEquiv p hp x).1 ∈ padicOneAddPSubgroup p :=
      (mem_padicOneAddPSubgroup_iff_norm p).mpr
        (((mem_padicPrincipalFiltration_iff_norm p).mp hx).trans
          (padic_zpow_neg_antitone p n.2))
    let v' : padicOneAddPSubgroup p := ⟨(padicPartialGroupMulEquiv p hp x).1, hmemP⟩
    have htuple : x = (1, 1, v') :=
      (padicPartialGroupMulEquiv p hp).injective (by ext; simp [v'])
    refine ⟨congrArg Prod.fst htuple, congrArg (fun y ↦ y.2.1) htuple, ?_⟩
    rw [congrArg (fun y ↦ y.2.2) htuple]; exact hx
  · rintro ⟨hk, hε, hv⟩
    rcases x with ⟨k, ε, v⟩; dsimp only at hk hε hv; rw [hk, hε]
    obtain ⟨z, hz⟩ := hv; exact ⟨z, by simpa using hz⟩

/-- For every odd prime (`2 < p`), the canonical map
$G \to \varprojlim_{n \ge 1} G / U_n$ of `padicPrincipalFiltration p` is bijective. -/
theorem padicPrincipalFiltration_bijective_canonicalHom (hp : 2 < p) :
    Function.Bijective (padicPrincipalFiltration p).canonicalHom := by
  let e := padicPartialGroupMulEquiv p hp
  refine ⟨(padicPrincipalFiltration p).injective_canonicalHom_iff.mpr ?_, fun ξ ↦ ?_⟩
  · rw [eq_bot_iff]; intro g hg
    obtain ⟨⟨k, ε, v⟩, rfl⟩ := e.surjective g
    rcases (padicPartialGroupMulEquiv_mem_filtration_iff p hp ⟨1, le_rfl⟩ (k, ε, v)).mp
      (Subgroup.mem_iInf.mp hg ⟨1, le_rfl⟩) with ⟨rfl, rfl, _⟩
    have hv_all : v ∈ ⨅ n : {n : ℕ // 1 ≤ n}, padicOneAddPFiltration p n :=
      Subgroup.mem_iInf.mpr fun n ↦
        ((padicPartialGroupMulEquiv_mem_filtration_iff p hp n (1, 1, v)).mp
          (Subgroup.mem_iInf.mp hg n)).2.2
    have hv_bot : (⨅ n : {n : ℕ // 1 ≤ n}, padicOneAddPFiltration p n) = ⊥ :=
      (padicOneAddPFiltration p).injective_canonicalHom_iff.mp
        (padicOneAddPFiltration_bijective_canonicalHom p).1
    rw [hv_bot, Subgroup.mem_bot] at hv_all; subst hv_all
    change e 1 ∈ ⊥; rw [map_one]; exact Subgroup.one_mem ⊥
  · have hrep : ∀ n : {n : ℕ // 1 ≤ n},
        ∃ x : Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p,
          (QuotientGroup.mk (e x) : _ ⧸ padicPrincipalFiltration p n) = ξ n := fun n ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (ξ n)
      obtain ⟨x, rfl⟩ := e.surjective g; exact ⟨x, hg⟩
    choose x hx using hrep
    have hcompat : ∀ {m n : {n : ℕ // 1 ≤ n}}, m ≤ n →
        (x n).1 = (x m).1 ∧ (x n).2.1 = (x m).2.1 ∧
          ((x m).2.2)⁻¹ * (x n).2.2 ∈ padicOneAddPFiltration p m := by
      intro m n hmn
      have htr : GroupQuotient.mapInclusion ((padicPrincipalFiltration p).antitone hmn)
          (QuotientGroup.mk (e (x n))) = QuotientGroup.mk (e (x m)) := by
        rw [hx n, hx m]; exact ξ.2 hmn
      rw [GroupQuotient.mapInclusion_mk, QuotientGroup.eq, ← map_inv, ← map_mul] at htr
      have hinv : e ((x m)⁻¹ * x n) ∈ padicPrincipalFiltration p m := by
        have h' := (padicPrincipalFiltration p m).inv_mem htr
        rwa [← map_inv, mul_inv_rev, inv_inv] at h'
      rcases (padicPartialGroupMulEquiv_mem_filtration_iff p hp m ((x m)⁻¹ * x n)).mp hinv with
        ⟨hk, hε, hv⟩
      exact ⟨(inv_mul_eq_one.mp hk).symm, (inv_mul_eq_one.mp hε).symm, hv⟩
    let η : (padicOneAddPFiltration p).QuotientLimit :=
      ⟨fun n ↦ QuotientGroup.mk (x n).2.2, fun m n hmn ↦ by
        rw [GroupQuotient.mapInclusion_mk, QuotientGroup.eq]
        simpa using (padicOneAddPFiltration p m).inv_mem (hcompat hmn).2.2⟩
    obtain ⟨v_lim, hv_lim⟩ := (padicOneAddPFiltration_bijective_canonicalHom p).2 η
    let n₁ : {n : ℕ // 1 ≤ n} := ⟨1, le_rfl⟩
    refine ⟨e ((x n₁).1, (x n₁).2.1, v_lim), GroupFiltration.QuotientLimit.ext fun n ↦ ?_⟩
    rw [GroupFiltration.canonicalHom_apply, ← hx n, QuotientGroup.eq, ← map_inv, ← map_mul]
    have hvn : QuotientGroup.mk v_lim =
        (QuotientGroup.mk (x n).2.2 : _ ⧸ padicOneAddPFiltration p n) := by
      simpa [GroupFiltration.canonicalHom_apply, η] using
        congrArg (fun w : (padicOneAddPFiltration p).QuotientLimit ↦ w n) hv_lim
    rw [QuotientGroup.eq] at hvn
    have hkn : (x n).1 = (x n₁).1 := (hcompat (m := n₁) (n := n) n.2).1
    have hεn : (x n).2.1 = (x n₁).2.1 := (hcompat (m := n₁) (n := n) n.2).2.1
    exact (padicPartialGroupMulEquiv_mem_filtration_iff p hp n _).mpr
      ⟨by simp [hkn], by simp [hεn], hvn⟩

/-- The filtration topology `(padicPrincipalFiltration p).topology` on `padicPartialGroup p`
coincides with the subspace topology inherited from $\mathbb{Q}_p$. -/
theorem padicPrincipalFiltration_topology_eq_induced :
    (padicPrincipalFiltration p).topology =
      TopologicalSpace.induced (fun g : padicPartialGroup p ↦ ((g.1 : ℚ_[p]ˣ) : ℚ_[p]))
        inferInstance := by
  let ι : padicPartialGroup p → ℚ_[p] := fun g ↦ ((g.1 : ℚ_[p]ˣ) : ℚ_[p])
  apply le_antisymm
  · rw [(padicPrincipalFiltration p).topology_le_iff]
    intro g s hs
    rw [nhds_induced, Filter.mem_comap] at hs
    rcases hs with ⟨U, hU, hUs⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    have hrg : 0 < ‖ι g‖ := norm_pos_iff.mpr g.1.ne_zero
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (div_pos hε hrg)
    refine ⟨⟨k + 1, Nat.le_add_left 1 k⟩, fun h hh ↦ ?_⟩
    rcases GroupFiltration.mem_orbitSet_iff.mp hh with ⟨u, hu, rfl⟩
    apply hUs; apply hball; rw [Metric.mem_ball, dist_eq_norm]
    have hid : ι (g * u) - ι g = ι g * (ι u - 1) := by
      change (g.1 : ℚ_[p]) * (u.1 : ℚ_[p]) - (g.1 : ℚ_[p]) =
        (g.1 : ℚ_[p]) * ((u.1 : ℚ_[p]) - 1)
      rw [mul_sub, mul_one]
    rw [hid, norm_mul]
    have hu_norm : ‖ι u - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
      ((mem_padicPrincipalFiltration_iff_norm p).mp hu).trans
        (padic_zpow_neg_antitone p (Nat.le_succ k))
    exact (mul_le_mul_of_nonneg_left hu_norm hrg.le).trans_lt ((lt_div_iff₀' hrg).mp hk)
  · rw [le_iff_nhds]
    intro g s hs
    obtain ⟨n, _, hn_sub⟩ := ((padicPrincipalFiltration p).hasBasis_nhds g).mem_iff.mp hs
    have hrg : 0 < ‖ι g‖ := norm_pos_iff.mpr g.1.ne_zero
    have hrn : 0 < (p : ℝ) ^ (-(n.1 : ℤ)) :=
      zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (-(n.1 : ℤ))
    rw [nhds_induced, Filter.mem_comap]
    refine ⟨Metric.ball (ι g) (‖ι g‖ * (p : ℝ) ^ (-(n.1 : ℤ))),
      Metric.ball_mem_nhds (ι g) (mul_pos hrg hrn), fun h hh ↦ hn_sub ?_⟩
    refine GroupFiltration.mem_orbitSet_iff.mpr ⟨g⁻¹ * h, ?_, by simp⟩
    rw [mem_padicPrincipalFiltration_iff_norm]
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hh
    have hid : ι (g⁻¹ * h) - 1 = (ι g)⁻¹ * (ι h - ι g) := by
      change ((g.1⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (h.1 : ℚ_[p]) - 1 =
        (g.1 : ℚ_[p])⁻¹ * ((h.1 : ℚ_[p]) - (g.1 : ℚ_[p]))
      rw [Units.val_inv_eq_inv_val, mul_sub, inv_mul_cancel₀ g.1.ne_zero]
    rw [hid, norm_mul, norm_inv]
    exact (mul_lt_mul_of_pos_left hh (inv_pos.mpr hrg)).le.trans_eq (inv_mul_cancel_left₀ hrg.ne' _)

/-- In the subspace topology on `padicPartialGroup p` inherited from $\mathbb{Q}_p$, the principal
unit subgroups `padicPrincipalFiltration p n` ($n \ge 1$) form a neighborhood basis of `1`. -/
theorem padicPrincipalFiltration_hasBasis_nhds_one :
    (@nhds (padicPartialGroup p)
      (TopologicalSpace.induced (fun g : padicPartialGroup p ↦ ((g.1 : ℚ_[p]ˣ) : ℚ_[p]))
        inferInstance) 1).HasBasis
      (fun _ : {n : ℕ // 1 ≤ n} ↦ True)
      (fun n ↦ (padicPrincipalFiltration p n : Set (padicPartialGroup p))) := by
  rw [← padicPrincipalFiltration_topology_eq_induced p]
  simpa only [GroupFiltration.orbitSet_one] using (padicPrincipalFiltration p).hasBasis_nhds 1

private lemma continuous_padicPartialGroupMulEquiv (hp : 2 < p) :
    Continuous ⇑(padicPartialGroupMulEquiv p hp) := by
  rw [continuous_prod_of_discrete_left]; intro k
  rw [continuous_prod_of_discrete_left]; intro ε
  have hconst : Continuous (fun v : padicOneAddPSubgroup p ↦
      padicPartialGroupMulEquiv p hp (k, ε, 1) *
        (⟨v.1, padicOneAddPSubgroup_le_padicPartialGroup p v.2⟩ : padicPartialGroup p)) :=
    continuous_const.mul (continuous_subtype_val.subtype_mk _)
  refine hconst.congr fun v ↦ ?_
  calc padicPartialGroupMulEquiv p hp (k, ε, 1) *
        (⟨v.1, padicOneAddPSubgroup_le_padicPartialGroup p v.2⟩ : padicPartialGroup p)
      = padicPartialGroupMulEquiv p hp (k, ε, 1) * padicPartialGroupMulEquiv p hp (1, 1, v) := by
        congr 1; apply Subtype.ext; apply Units.ext
        rw [val_coe_padicPartialGroupMulEquiv]
        simp only [toAdd_one, zpow_zero, Units.val_one, Int.cast_one, one_mul]
    _ = padicPartialGroupMulEquiv p hp ((k, ε, 1) * (1, 1, v)) := (map_mul _ _ _).symm
    _ = padicPartialGroupMulEquiv p hp (k, ε, v) := by
        simp only [Prod.mk_mul_mk, mul_one, one_mul]

private lemma continuous_padicPartialGroupMulEquiv_symm (hp : 2 < p) :
    Continuous ⇑(padicPartialGroupMulEquiv p hp).symm := by
  refine continuous_of_continuousAt_one (padicPartialGroupMulEquiv p hp).symm.toMonoidHom ?_
  have hle : (inferInstance : TopologicalSpace (padicPartialGroup p)) ≤
      TopologicalSpace.induced (fun g : padicPartialGroup p ↦ ((g.1 : ℚ_[p]ˣ) : ℚ_[p]))
        inferInstance :=
    continuous_iff_le_induced.mp (Units.continuous_val.comp continuous_subtype_val)
  have hV : (padicPrincipalFiltration p ⟨1, le_rfl⟩ : Set (padicPartialGroup p)) ∈
      𝓝 (1 : padicPartialGroup p) := by
    have h1 := (padicPrincipalFiltration_hasBasis_nhds_one p).mem_of_mem (i := ⟨1, le_rfl⟩) trivial
    exact @nhds_mono (padicPartialGroup p) inferInstance _ 1 hle _ h1
  have heq : ∀ (g : padicPartialGroup p)
      (hg : g ∈ (padicPrincipalFiltration p ⟨1, le_rfl⟩ : Set (padicPartialGroup p))),
      (padicPartialGroupMulEquiv p hp).symm g =
        (1, 1, ⟨g.1, (padicOneAddPSubgroup_eq_pow_one p).symm ▸ hg⟩) := by
    intro g hg
    exact (padicPartialGroupMulEquiv p hp).symm_apply_eq.mpr <| Subtype.ext <| Units.ext <| by
      rw [val_coe_padicPartialGroupMulEquiv]
      simp only [toAdd_one, zpow_zero, Units.val_one, Int.cast_one, one_mul]
  have h1 : ContinuousAt (fun g : padicPartialGroup p ↦
      ((padicPartialGroupMulEquiv p hp).symm g).1) 1 :=
    (continuousAt_const (y := (1 : Multiplicative ℤ))).congr_of_eventuallyEq <|
      Filter.eventually_of_mem hV fun g hg ↦ congrArg Prod.fst (heq g hg)
  have h2 : ContinuousAt (fun g : padicPartialGroup p ↦
      ((padicPartialGroupMulEquiv p hp).symm g).2.1) 1 :=
    (continuousAt_const (y := (1 : ℤˣ))).congr_of_eventuallyEq <|
      Filter.eventually_of_mem hV fun g hg ↦ congrArg (fun x ↦ x.2.1) (heq g hg)
  have h3 : ContinuousAt (fun g : padicPartialGroup p ↦
      ((padicPartialGroupMulEquiv p hp).symm g).2.2) 1 := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    exact continuous_subtype_val.continuousAt.congr_of_eventuallyEq <|
      Filter.eventually_of_mem hV fun g hg ↦
        congrArg (fun x ↦ (x.2.2 : ℚ_[p]ˣ)) (heq g hg)
  exact h1.prodMk (h2.prodMk h3)

/-- Topological-group isomorphism
$p^{\mathbb{Z}} \times \{\pm 1\} \times (1 + p\mathbb{Z}_p) \simeq_t^* G$
(`\label{ex:nonhyperfield}`, `band.tex:2466–2472`), where the first two factors are discrete and
`padicOneAddPSubgroup p` and `padicPartialGroup p` carry the subspace topology from
$\mathbb{Q}_p^\times$. -/
noncomputable def padicPartialGroupContinuousMulEquiv (hp : 2 < p) :
    (Multiplicative ℤ × ℤˣ × padicOneAddPSubgroup p) ≃ₜ* padicPartialGroup p where
  __ := padicPartialGroupMulEquiv p hp
  continuous_toFun := continuous_padicPartialGroupMulEquiv p hp
  continuous_invFun := continuous_padicPartialGroupMulEquiv_symm p hp

/-- Canonical Krasner reconstruction band isomorphism
$B_G \xrightarrow{\simeq} \varprojlim_{n \ge 1} B_G / U_n$ for `padicPartialBand p` ($p > 3$). -/
noncomputable def padicPartialBandKrasnerEquiv (hp : 3 < p) :
    padicPartialBand p ≃ᵇ
      ((padicPrincipalFiltration p).toBandFiltration
        (neg_one_mem_padicPartialGroup p)).KrasnerCompletion :=
  partialFieldKrasnerEquiv (neg_one_mem_padicPartialGroup p) (padicPrincipalFiltration p)
    (padicPrincipalFiltration_bijective_canonicalHom p (lt_trans (by decide : 2 < 3) hp))
    (padicPrincipalFiltration_topology_eq_induced p).le

/-- Forward evaluation of `padicPartialBandKrasnerEquiv`. -/
@[simp, grind =] theorem padicPartialBandKrasnerEquiv_apply (hp : 3 < p)
    (a : padicPartialBand p) :
    padicPartialBandKrasnerEquiv p hp a =
      ((padicPrincipalFiltration p).toBandFiltration
        (neg_one_mem_padicPartialGroup p)).canonicalHom a := by
  dsimp only [padicPartialBandKrasnerEquiv]
  exact partialFieldKrasnerEquiv_apply (neg_one_mem_padicPartialGroup p)
    (padicPrincipalFiltration p)
    (padicPrincipalFiltration_bijective_canonicalHom p (lt_trans (by decide : 2 < 3) hp))
    (padicPrincipalFiltration_topology_eq_induced p).le a

/-! ### Non-Membership of $2$ for $p > 3$ and Separation from Krasner Hyperfields -/

/-- For every prime $p > 3$, $(2 : \mathbb{Q}_p)$ does not belong to
`partialFieldSubband (padicPartialGroup p) (neg_one_mem_padicPartialGroup p)`, because $v_p(2) = 0$
and $2 \not\equiv \pm 1 \pmod{p}$. -/
theorem two_notMem_padicPartialSubband (hp : 3 < p) :
    (2 : ℚ_[p]) ∉ partialFieldSubband (padicPartialGroup p) (neg_one_mem_padicPartialGroup p) := by
  rw [mem_partialFieldSubband_iff]
  rintro (h20 | ⟨u, ⟨k, ε, z, hu⟩, hu2⟩)
  · exact (by norm_num : (2 : ℚ_[p]) ≠ 0) h20
  · rw [hu2] at hu
    have hcop : p.Coprime 2 :=
      (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
        not_lt_of_ge (Nat.le_of_dvd (by decide) hdvd) (lt_trans (by decide : 2 < 3) hp)
    have hnorm2 : ‖(2 : ℚ_[p])‖ = 1 := by
      simpa using (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr hcop
    have hk0 : k = 0 := padic_exp_eq_zero_of_norm_one p hnorm2 hu
    rw [hk0, zpow_zero, one_mul] at hu
    have hint : (2 : ℤ_[p]) = ((ε : ℤ) : ℤ_[p]) * (1 + (p : ℤ_[p]) * z) :=
      PadicInt.coe_inj.mp (by push_cast; exact hu)
    have hmod := congrArg (PadicInt.toZMod (p := p)) hint
    rw [map_mul, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero, mul_one] at hmod
    have h2cast : PadicInt.toZMod (2 : ℤ_[p]) = ((2 : ℕ) : ZMod p) := by
      simpa using map_natCast (PadicInt.toZMod (p := p)) 2
    rw [h2cast] at hmod
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, map_one] at hmod
      have h10 : ((1 : ℕ) : ZMod p) = 0 := by
        have hsub := congrArg (· - 1) hmod
        have lhs : ((2 : ℕ) : ZMod p) - 1 = ((1 : ℕ) : ZMod p) := by push_cast; ring
        rwa [lhs, sub_self] at hsub
      exact (Fact.out : p.Prime).not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp h10)
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one] at hmod
      have h30 : ((3 : ℕ) : ZMod p) = 0 := by
        have hadd := congrArg (· + 1) hmod
        have lhs : ((2 : ℕ) : ZMod p) + 1 = ((3 : ℕ) : ZMod p) := by push_cast; ring
        rwa [lhs, neg_add_cancel] at hadd
      exact not_lt_of_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h30)) hp

/-- For every prime $p > 3$, `padicPartialBand p` is not isomorphic in the category of bands to
`HyperringBand H` for any commutative Krasner hyperring `H`. -/
theorem padicPartialBand_isEmpty_bandEquiv_hyperring (hp : 3 < p) (H : Type w)
    [CommKrasnerHyperring H] : IsEmpty (padicPartialBand p ≃ᵇ HyperringBand H) := by
  refine Band.isEmpty_bandEquiv_hyperringBand_of_add_notMem'
    (partialFieldSubband (padicPartialGroup p) (neg_one_mem_padicPartialGroup p))
    (a := 1) (b := 1) ?_ H
  rw [OneMemClass.coe_one, one_add_one_eq_two]
  exact two_notMem_padicPartialSubband p hp

/-- For every prime $p > 3$, `padicPartialBand p` does not arise as the band associated with any
Krasner hyperfield `H` (`IsEmpty (padicPartialBand p ≃ᵇ HyperringBand H)`). -/
theorem padicPartialBand_isEmpty_bandEquiv_hyperfield (hp : 3 < p) (H : Type w)
    [KrasnerHyperfield H] : IsEmpty (padicPartialBand p ≃ᵇ HyperringBand H) :=
  padicPartialBand_isEmpty_bandEquiv_hyperring p hp H

/-- Summary theorem for the $p$-adic non-hyperfield idyll ($p > 3$):
`padicPartialBand p` is an idyll whose canonical morphism to its Krasner completion is an
isomorphism of bands, yet it is not isomorphic as a band to `HyperringBand H` for any Krasner
hyperfield `H`. -/
theorem padicPartialBand_reconstructible_and_not_hyperfield (hp : 3 < p) :
    let U := (padicPrincipalFiltration p).toBandFiltration (neg_one_mem_padicPartialGroup p)
    (∃ e : padicPartialBand p ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a) ∧
      ∀ (H : Type w) [KrasnerHyperfield H], IsEmpty (padicPartialBand p ≃ᵇ HyperringBand H) :=
  ⟨⟨padicPartialBandKrasnerEquiv p hp, padicPartialBandKrasnerEquiv_apply p hp⟩,
    fun H _ ↦ padicPartialBand_isEmpty_bandEquiv_hyperfield p hp H⟩

end PartialGroupAndFiltration

/-! ### Sharpness of $p > 3$ and Concrete $p = 5$ Instantiation -/

/-- Sharpness at $p = 2$: $(2 : \mathbb{Q}_2) = 2^1 \cdot 1 \cdot (1 + 2 \cdot 0)$ belongs to
`partialFieldSubband (padicPartialGroup 2) (neg_one_mem_padicPartialGroup 2)`. -/
theorem two_mem_padicPartialSubband_two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (2 : ℚ_[2]) ∈ partialFieldSubband (padicPartialGroup 2) (neg_one_mem_padicPartialGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_partialFieldSubband_iff]
  exact Or.inr ⟨Units.mk0 (2 : ℚ_[2]) (by norm_num), ⟨1, 1, 0, by simp⟩, rfl⟩

/-- Sharpness at $p = 3$: $(2 : \mathbb{Q}_3) = 3^0 \cdot (-1) \cdot (1 + 3 \cdot (-1))$ belongs to
`partialFieldSubband (padicPartialGroup 3) (neg_one_mem_padicPartialGroup 3)`. -/
theorem two_mem_padicPartialSubband_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (2 : ℚ_[3]) ∈ partialFieldSubband (padicPartialGroup 3) (neg_one_mem_padicPartialGroup 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [mem_partialFieldSubband_iff]
  exact Or.inr ⟨Units.mk0 (2 : ℚ_[3]) (by norm_num), ⟨0, -1, -1, by norm_num⟩, rfl⟩

/-- Concrete non-vacuity witness at $p = 5$: `padicPartialBand 5` is a nontrivial reconstructible
idyll that is not isomorphic as a band to `HyperringBand H` for any Krasner hyperfield `H`. -/
theorem exists_five_adic_reconstructible_idyll_not_hyperfield :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let U := (padicPrincipalFiltration 5).toBandFiltration (neg_one_mem_padicPartialGroup 5)
    Nontrivial (padicPartialBand 5) ∧
      Band.IsIdyll (padicPartialBand 5) ∧
      (∃ e : padicPartialBand 5 ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a) ∧
      ∀ (H : Type w) [KrasnerHyperfield H], IsEmpty (padicPartialBand 5 ≃ᵇ HyperringBand H) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨inferInstance, inferInstance,
    padicPartialBand_reconstructible_and_not_hyperfield 5 (by decide)⟩

end Papers.arxiv_2609_00820

end
