module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Gong, Yuan Lu, Yong Yang, Michael
   Ruofan Zeng, "On Intersections of System Normalizers", arXiv:2609.22764,
   https://arxiv.org/abs/2609.22764v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22764.GroupConstruction

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Minimum System-Normalizer Intersection Count of $G_{m,q}$

This module formalizes the minimum conjugate and system-normalizer intersection counts for
`ShearAffineGroup F m` and `PaperGroup q m hq`:

1. **Lower bound (`not_trivial_inter_conj_HSub_of_le`)**:
   For any field $F$, any $m \ge 1$, and any $1 \le k \le m$, no $k$ conjugates of $H$ have trivial
   intersection, because the kernel of $\mathbf{b} \mapsto (\mathbf{b}\cdot(\mathbf{x}_i -
   \mathbf{x}_1))_{2 \le i \le k}$ on $\mathsf{X} = F^m$ has dimension $\ge m - k + 1 > 0$.
2. **Upper bound (`exists_conj_HSub_inter_eq_bot`)**:
   The $m + 1$ conjugates $H$ and $\tau_{(\mathbf{e}_j, 0)} H \tau_{(\mathbf{e}_j, 0)}^{-1}$
   ($1 \le j \le m$) have trivial intersection.
3. **Exact minimum (`prop_minimum`, `prop_minimum_primePow`)**:
   Both the least number of conjugates of $H$ with trivial intersection and
   `Group.minSystemNormalizerInterCount (PaperGroup q m hq)` equal $m + 1$.

## Main declarations

- `not_trivial_inter_conj_HSub_of_le`, `exists_conj_HSub_inter_eq_bot`
- `prop_minimum`, `prop_minimum_primePow`

## Source correspondence

- `On_Intersections_of_System_Normalizers_2_.tex`:
  - Section 3.1, `\label{prop:minimum}` (lines 166–202):
    `not_trivial_inter_conj_HSub_of_le`, `exists_conj_HSub_inter_eq_bot`, `prop_minimum`,
    `prop_minimum_primePow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise
open PaperLib

namespace Papers.arxiv_2609_22764

private lemma mem_conj_smul_iff {G : Type*} [Group G] (g : G) (K : Subgroup G) (x : G) :
    x ∈ MulAut.conj g • K ↔ g⁻¹ * x * g ∈ K := by
  change x ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ K
  rw [Subgroup.mem_map_equiv]
  rfl

private lemma conj_τ_uElem_smul {F : Type*} [Field F] {m : ℕ}
    (a₀ : VSpace F m) (b : XSpace F m) (v : VSpace F m) :
    MulAut.conj (τ F m a₀) (uElem F m b) • v =
      (v.1, v.2 + b ⬝ᵥ (v.1 - a₀.1)) := by
  simp only [MulAut.conj_apply, mul_smul, inv_τ, τ_smul, uElem_smul]
  have hsub : (-a₀ + v).1 = v.1 - a₀.1 := by
    change -a₀.1 + v.1 = v.1 - a₀.1
    abel
  rw [hsub]
  refine Prod.ext ?_ ?_
  · change a₀.1 + (v.1 - a₀.1) = v.1
    abel
  · change a₀.2 + (-a₀.2 + v.2 + b ⬝ᵥ (v.1 - a₀.1)) = v.2 + b ⬝ᵥ (v.1 - a₀.1)
    abel

private lemma conj_τ_uElem_ne_one {F : Type*} [Field F] {m : ℕ}
    (a₀ : VSpace F m) {b : XSpace F m} (hb : b ≠ 0) :
    MulAut.conj (τ F m a₀) (uElem F m b) ≠ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  intro h
  let w : VSpace F m := (a₀.1 + Pi.single j (1 : F), 0)
  have hsmul := congrArg (fun g : ShearAffineGroup F m ↦ (g • w).2) h
  rw [conj_τ_uElem_smul, one_smul] at hsmul
  have hsub : w.1 - a₀.1 = Pi.single j (1 : F) := by
    change a₀.1 + Pi.single j (1 : F) - a₀.1 = Pi.single j (1 : F)
    abel
  change w.2 + b ⬝ᵥ (w.1 - a₀.1) = w.2 at hsmul
  rw [hsub, dotProduct_single, mul_one] at hsmul
  have hw2 : w.2 = 0 := rfl
  rw [hw2, zero_add] at hsmul
  exact hj hsmul

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm))

private lemma subgroup_bot_ne_top {F : Type*} [Field F] {m : ℕ} :
    (⊥ : Subgroup (ShearAffineGroup F m)) ≠ ⊤ := by
  intro h
  have hmem : τ F m (0, 1) ∈ (⊥ : Subgroup (ShearAffineGroup F m)) := h ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem
  have h01 := congrArg (fun x : ShearAffineGroup F m ↦ (Multiplicative.toAdd x.left).2) hmem
  simp at h01

/-- No $k$ conjugates of $H$ with $1 \le k \le m$ have trivial intersection when $m \ge 1$. -/
theorem not_trivial_inter_conj_HSub_of_le (F : Type*) [Field F] {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (g : Fin k → ShearAffineGroup F m) :
    (⨅ i : Fin k, MulAut.conj (g i) • HSub F m) ≠ ⊥ := by
  have hτ : ∀ x : ShearAffineGroup F m,
      MulAut.conj x • HSub F m = MulAut.conj (τ F m (Multiplicative.toAdd x.left)) • HSub F m := by
    intro x
    let r : ShearAffineGroup F m := SemidirectProduct.inr x.right
    have hx_eq : x = τ F m (Multiplicative.toAdd x.left) * r :=
      SemidirectProduct.ext (by simp [r]) (by simp [r])
    have hinr_H : MulAut.conj r • HSub F m = HSub F m := by
      ext y
      rw [mem_conj_smul_iff, mem_HSub_iff, mem_HSub_iff, ← map_inv]
      simp only [r, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, one_mul]
      constructor
      · intro h
        have h1 := congrArg (x.right : MulAut (Multiplicative (VSpace F m))) h
        simpa [map_one] using h1
      · intro h
        simp [h]
    have hleft_eq : (τ F m (Multiplicative.toAdd x.left) * r).left = x.left := by
      simp [r]
    rw [hx_eq, hleft_eq, map_mul, mul_smul, hinr_H]
  let a : Fin k → VSpace F m := fun i ↦ Multiplicative.toAdd (g i).left
  have hinter_eq : (⨅ i : Fin k, MulAut.conj (g i) • HSub F m) =
      ⨅ i : Fin k, MulAut.conj (τ F m (a i)) • HSub F m :=
    iInf_congr fun i ↦ hτ (g i)
  rw [hinter_eq]
  let i₀ : Fin k := ⟨0, hk1⟩
  let x : Fin (k - 1) → XSpace F m := fun j ↦ (a ⟨j.1 + 1, by omega⟩).1 - (a i₀).1
  let L : XSpace F m →ₗ[F] (Fin (k - 1) → F) :=
    { toFun := fun b j ↦ b ⬝ᵥ x j
      map_add' := fun b c ↦ funext fun j ↦ add_dotProduct b c (x j)
      map_smul' := fun r b ↦ funext fun j ↦ smul_dotProduct r b (x j) }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    omega
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hnotinj
  obtain ⟨b, hbker, hbne⟩ := hnotinj
  let u : ShearAffineGroup F m := MulAut.conj (τ F m (a i₀)) (uElem F m b)
  have hu_ne : u ≠ 1 := conj_τ_uElem_ne_one (a i₀) hbne
  have hu_mem : u ∈ ⨅ i : Fin k, MulAut.conj (τ F m (a i)) • HSub F m := by
    rw [Subgroup.mem_iInf]
    intro i
    rw [mem_conj_τ_HSub_iff, conj_τ_uElem_smul]
    have hdot : b ⬝ᵥ ((a i).1 - (a i₀).1) = 0 := by
      by_cases hi0 : i.1 = 0
      · have hieq : i = i₀ := Fin.ext hi0
        rw [hieq, sub_self, dotProduct_zero]
      · let j : Fin (k - 1) := ⟨i.1 - 1, by omega⟩
        have hieq : (⟨j.1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by simp [j]; omega)
        have hj : L b j = 0 := congrArg (fun f : Fin (k - 1) → F ↦ f j) hbker
        simpa [L, x, hieq] using hj
    rw [hdot, add_zero]
  intro hbot
  rw [hbot, Subgroup.mem_bot] at hu_mem
  exact hu_ne hu_mem

/-- The $m + 1$ conjugates $H$ and $\tau_{(\mathbf{e}_j, 0)} H \tau_{(\mathbf{e}_j, 0)}^{-1}$
($1 \le j \le m$) have trivial intersection when $m \ge 1$ and $2 \ne 0$. -/
theorem exists_conj_HSub_inter_eq_bot (F : Type*) [Field F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    ∃ a : Fin (m + 1) → VSpace F m,
      Function.Injective a ∧
      (⨅ i : Fin (m + 1), MulAut.conj (τ F m (a i)) • HSub F m) = ⊥ := by
  let a : Fin (m + 1) → VSpace F m :=
    Fin.cases 0 (fun j : Fin m ↦ (Pi.single j (1 : F), 0))
  refine ⟨a, ?_, ?_⟩
  · intro i₁ i₂ h
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => rfl
      | succ j₂ =>
        exfalso
        have h0 := congrArg (fun v : VSpace F m ↦ v.1 j₂) h
        change (0 : XSpace F m) j₂ = (Pi.single j₂ (1 : F) : XSpace F m) j₂ at h0
        simp at h0
    | succ j₁ =>
      induction i₂ using Fin.cases with
      | zero =>
        exfalso
        have h0 := congrArg (fun v : VSpace F m ↦ v.1 j₁) h
        change (Pi.single j₁ (1 : F) : XSpace F m) j₁ = (0 : XSpace F m) j₁ at h0
        simp at h0
      | succ j₂ =>
        congr 1
        by_contra hne
        have h0 := congrArg (fun v : VSpace F m ↦ v.1 j₁) h
        change (Pi.single j₁ (1 : F) : XSpace F m) j₁ =
          (Pi.single j₂ (1 : F) : XSpace F m) j₁ at h0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
        exact one_ne_zero h0
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    have hg0 : g ∈ MulAut.conj (τ F m (a 0)) • HSub F m := hg 0
    have ha0 : a 0 = 0 := rfl
    rw [ha0, τ_zero, map_one, one_smul, mem_HSub_iff] at hg0
    obtain ⟨⟨b, s⟩, hs⟩ := (hAutMulEquiv F m h2).symm.surjective g.right
    have hgr : g.right.1 = hAutPairHom F m (b, s) := congrArg Subtype.val hs.symm
    let j₀ : Fin m := ⟨0, hm⟩
    have hs0 : Multiplicative.toAdd s = 0 := by
      rcases zmod_two_cases (Multiplicative.toAdd s) with h | hs1
      · exact h
      · exfalso
        have hgj₀ := hg j₀.succ
        have haj₀ : a j₀.succ = (Pi.single j₀ (1 : F), 0) := rfl
        rw [haj₀, mem_conj_τ_HSub_iff] at hgj₀
        have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
        have hcoord := congrArg (fun v : VSpace F m ↦ v.1 j₀) hgj₀
        simp only [smul_def, hg0, toAdd_one, zero_add] at hcoord
        rw [hgr] at hcoord
        simp only [hAutPairHom_apply, zmodTwoPowHom_apply, MulAut.mul_apply,
          hs1, h1, pow_one] at hcoord
        change (Multiplicative.toAdd (shearAut F m (Multiplicative.toAdd b)
          (Multiplicative.ofAdd (-(Pi.single j₀ (1 : F), (0 : F)))))).1 j₀ = 1 at hcoord
        rw [shearAut_apply] at hcoord
        simp only [Prod.fst_neg, Pi.neg_apply, Pi.single_eq_same] at hcoord
        have h20 : (2 : F) = 0 := by
          rw [← one_add_one_eq_two]
          exact eq_neg_iff_add_eq_zero.mp hcoord.symm
        exact h2 h20
    have hb0 : Multiplicative.toAdd b = 0 := by
      ext j
      have hgj := hg j.succ
      have haj : a j.succ = (Pi.single j (1 : F), 0) := rfl
      rw [haj, mem_conj_τ_HSub_iff] at hgj
      have hcoord := congrArg Prod.snd hgj
      simp only [smul_def, hg0, toAdd_one, zero_add] at hcoord
      rw [hgr] at hcoord
      simp only [hAutPairHom_apply, zmodTwoPowHom_apply, hs0, ZMod.val_zero, pow_zero,
        shearHom_apply, shearAut_apply, dotProduct_single, mul_one, zero_add] at hcoord
      exact hcoord
    have hright1 : g.right = 1 := by
      apply Subtype.ext
      rw [hgr]
      simp [hs0, hb0]
    exact SemidirectProduct.ext hg0 hright1

/-- For every finite field $F$ with $2 \ne 0$ and every $m \ge 1$, the least number of conjugates of
`HSub F m` in `ShearAffineGroup F m` with trivial intersection is $m + 1$, and
`Group.minSystemNormalizerInterCount (ShearAffineGroup F m) = m + 1`. -/
theorem prop_minimum (F : Type*) [Field F] [Finite F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    sInf { k : ℕ | ∃ S : Finset (Subgroup (ShearAffineGroup F m)),
      S.Nonempty ∧ S.card = k ∧
      (∀ D ∈ S, ∃ g : ShearAffineGroup F m, D = MulAut.conj g • HSub F m) ∧
      (⨅ D ∈ S, D) = ⊥ } = m + 1 ∧
    Group.minSystemNormalizerInterCount (ShearAffineGroup F m) = m + 1 := by
  classical
  obtain ⟨_, _, hhyper, _, hsys_conj, _⟩ := lem_affine F m h2
  obtain ⟨a, ha_inj, ha_inter⟩ := exists_conj_HSub_inter_eq_bot F hm h2
  let Dfam : Fin (m + 1) → Subgroup (ShearAffineGroup F m) :=
    fun i ↦ MulAut.conj (τ F m (a i)) • HSub F m
  have hDfam_inj : Function.Injective Dfam := by
    intro i₁ i₂ h
    exact ha_inj ((conj_τ_HSub_inj h2).mp h)
  have hDfam_sys : ∀ i, (Dfam i).IsSystemNormalizer :=
    fun i ↦ (hsys_conj _).mpr ⟨τ F m (a i), rfl⟩
  have hDfam_inter : (⨅ i, Dfam i) = Subgroup.hypercenter (ShearAffineGroup F m) :=
    ha_inter.trans hhyper.symm
  have hhyper_ne_top : Subgroup.hypercenter (ShearAffineGroup F m) ≠ ⊤ := by
    rw [hhyper]
    exact subgroup_bot_ne_top
  have hmin_sys : Group.minSystemNormalizerInterCount (ShearAffineGroup F m) = m + 1 := by
    refine le_antisymm ?_ ?_
    · exact Group.minSystemNormalizerInterCount_le_of_exists_family
        hhyper_ne_top Dfam hDfam_sys hDfam_inter
    · refine Group.le_minSystemNormalizerInterCount_of_forall_family
        hhyper_ne_top ⟨m + 1, Dfam, hDfam_sys, hDfam_inter⟩ ?_
      intro k D hDsys hDinter
      by_contra hlt
      have hkm : k ≤ m := by omega
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have htop : (⊤ : Subgroup (ShearAffineGroup F m)) = ⊥ := by
          simpa [hhyper] using hDinter
        exact subgroup_bot_ne_top htop.symm
      · choose g hg using fun i ↦ (hsys_conj (D i)).mp (hDsys i)
        have hDeq : (⨅ i, D i) = ⨅ i, MulAut.conj (g i) • HSub F m := iInf_congr hg
        rw [hhyper, hDeq] at hDinter
        exact not_trivial_inter_conj_HSub_of_le F hkpos hkm g hDinter
  have hmin_conj :
      sInf { k : ℕ | ∃ S : Finset (Subgroup (ShearAffineGroup F m)),
        S.Nonempty ∧ S.card = k ∧
        (∀ D ∈ S, ∃ g : ShearAffineGroup F m, D = MulAut.conj g • HSub F m) ∧
        (⨅ D ∈ S, D) = ⊥ } = m + 1 := by
    let S₀ : Finset (Subgroup (ShearAffineGroup F m)) := Finset.univ.image Dfam
    have hS₀_ne : S₀.Nonempty := ⟨Dfam 0, Finset.mem_image_of_mem Dfam (Finset.mem_univ 0)⟩
    have hS₀_card : S₀.card = m + 1 :=
      (Finset.card_image_of_injective Finset.univ hDfam_inj).trans (by simp)
    have hS₀_conj : ∀ D ∈ S₀, ∃ g : ShearAffineGroup F m, D = MulAut.conj g • HSub F m := by
      intro D hD
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
      exact ⟨τ F m (a i), rfl⟩
    have hS₀_inter : (⨅ D ∈ S₀, D) = ⊥ := by
      rw [← ha_inter]
      ext x
      simp only [S₀, Subgroup.mem_iInf, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h i ↦ h (Dfam i) ⟨i, rfl⟩, by rintro h D ⟨i, rfl⟩; exact h i⟩
    refine le_antisymm (Nat.sInf_le ⟨S₀, hS₀_ne, hS₀_card, hS₀_conj, hS₀_inter⟩) ?_
    refine le_csInf ⟨m + 1, S₀, hS₀_ne, hS₀_card, hS₀_conj, hS₀_inter⟩ ?_
    rintro k ⟨S, hS_ne, rfl, hS_conj, hS_inter⟩
    have hS_sys : ∀ D ∈ S, D.IsSystemNormalizer :=
      fun D hD ↦ (hsys_conj D).mpr (hS_conj D hD)
    have hS_hyper : (⨅ D ∈ S, D) = Subgroup.hypercenter (ShearAffineGroup F m) :=
      hS_inter.trans hhyper.symm
    rw [← hmin_sys]
    exact Group.minSystemNormalizerInterCount_le_of_exists S hS_ne hS_sys hS_hyper
  exact ⟨hmin_conj, hmin_sys⟩

/-- For every odd prime power `q` and integer `m ≥ 1`, `Group.minSystemNormalizerInterCount` of
`PaperGroup q m hq` equals `m + 1`. -/
theorem prop_minimum_primePow {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q) (hm : 1 ≤ m) :
    Group.minSystemNormalizerInterCount (PaperGroup q m hq) = m + 1 :=
  (prop_minimum (PrimePowField q hq) hm (two_ne_zero_primePowField hq hodd)).2

end Papers.arxiv_2609_22764
