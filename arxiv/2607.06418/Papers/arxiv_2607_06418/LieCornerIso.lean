module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06418.LieIdempotentDiag

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Corner Isomorphism Lifting for Lie Isomorphisms (`arXiv:2607.06418`, §3, Lemma 2)

Formalizes Lemma 2 of `arXiv:2607.06418`: if $n \ge 3$, $h \in \Phi$ is an
idempotent, and
$\varphi : T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ[\Phi] T(S)^{(-)} / (\Phi \cdot I_S)$
satisfies $\varphi(e_{11}(h)) \equiv e_{11}(h) \pmod{\mathfrak{A}(S)}$, then on $hT(R)$ the
isomorphism $\varphi$ lifts to $\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}$ for a corner
algebra isomorphism $\psi : hR \simeqₐ[\Phi] hS$ and $g_1 \in UT(n, S)$,
$g_2 \in \mathrm{Diag}(S^\times)$.

## Main declarations

- `Papers.arxiv_2607_06418.lemma2_corner_iso`: lifting of $\varphi$ on $hT(R)$ to
  $\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Lemma 2 (lines 656–1135).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section Lemma2

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

private lemma ut_sum_coe_apply {R' : Type*} [Ring R'] [Algebra Φ R']
    {ι : Type*} (S : Finset ι) (f : ι → upperTriangularAlg Φ n R') (r s : Fin n) :
    ((∑ x ∈ S, f x : upperTriangularAlg Φ n R') : Matrix (Fin n) (Fin n) R') r s =
      ∑ x ∈ S, (f x : Matrix (Fin n) (Fin n) R') r s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, Matrix.add_apply, ih]

private lemma ut_decomp_sum {A' B' : Type*} [Ring A'] [Algebra Φ A'] [Ring B'] [Algebra Φ B']
    (ψ : A' →ₐ[Φ] B') (M : upperTriangularAlg Φ n A') (cM : Fin n → Φ)
    (hcM : ∀ i : Fin n, algebraMap Φ A' (cM i) = (M : Matrix (Fin n) (Fin n) A') i i) :
    liftAlgHom ψ M = (∑ i : Fin n, diagUnit i (cM i)) +
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        strictUnit p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
          (ψ ((M : Matrix (Fin n) (Fin n) A') p.1.1 p.1.2)) := by
  ext r s
  rw [liftAlgHom_apply, Subalgebra.coe_add, Matrix.add_apply, ut_sum_coe_apply, ut_sum_coe_apply]
  simp only [coe_diagUnit, coe_strictUnit, Matrix.single_apply]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have hdiag : (∑ i : Fin n, if i = r ∧ i = s then algebraMap Φ B' (cM i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1 <;> [exact absurd (h1.1.symm.trans h1.2) hrs.ne; rfl]
    rw [hdiag, zero_add,
      Finset.sum_eq_single ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩⟩]
    · simp
    · intro p _ hp
      have hp' : p.1 ≠ (r, s) := fun h ↦ hp (Subtype.ext h)
      simp only [ne_eq, Prod.ext_iff, not_and] at hp'
      split_ifs with h1 <;> [exact absurd h1.2 (hp' h1.1); rfl]
    · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
  · have hstrict : (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        if p.1.1 = r ∧ p.1.2 = r then ψ ((M : Matrix (Fin n) (Fin n) A') p.1.1 p.1.2) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hlt := (Finset.mem_filter.mp p.2).2
        split_ifs with h1 <;> [exact absurd (h1.1.trans h1.2.symm) hlt.ne; rfl]
    rw [hstrict, add_zero, Finset.sum_eq_single r]
    · simp [← hcM r]
    · intro i _ hir; simp [hir]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hdiag : (∑ i : Fin n, if i = r ∧ i = s then algebraMap Φ B' (cM i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1 <;> [exact absurd (h1.1.symm.trans h1.2) hsr.ne'; rfl]
    have hstrict : (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        if p.1.1 = r ∧ p.1.2 = s then ψ ((M : Matrix (Fin n) (Fin n) A') p.1.1 p.1.2) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hlt := (Finset.mem_filter.mp p.2).2
        split_ifs with h1
        · rw [h1.1, h1.2] at hlt; exact absurd hlt (lt_asymm hsr)
        · rfl
    rw [hdiag, hstrict, add_zero, isUpperTriangular_of_mem M hsr, map_zero]

private lemma cornerLieQuotientEquiv_mkLie_project
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h)
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh))
    (M' : upperTriangularAlg Φ n S)
    (hXM' : φ (mkLie (cornerEmbed (hh := hh) X)) = mkLie M') :
    cornerLieQuotientEquiv φ hh (mkLie X) = mkLie (cornerProject (hh := hh) M') := by
  refine cornerLieQuotientEquiv_mkLie_of_eq φ hh ?_
  rw [cornerEmbed_cornerProject_eq_smul, map_smul mkLie, ← hXM', ← map_smul φ, ← map_smul mkLie]
  congr 2; ext i j
  rw [Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def, cornerEmbed_apply,
    ((X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j).mul_val]

private def IsBlockDiagAt {A B : Type*} [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B]
    (φ' : LieQuotient Φ n A ≃ₗ⁅Φ⁆ LieQuotient Φ n B) (t : ℕ) : Prop :=
  ∀ i : Fin n, i.1 < t → ∃ U : upperTriangularAlg Φ n B,
    φ' (mkLie (diagUnit i 1)) = mkLie (diagUnit i 1 + U) ∧
    U ∈ strictUpperIdeal Φ n B ∧
    ∀ r s : Fin n, r.1 < t → (U : Matrix (Fin n) (Fin n) B) r s = 0

private lemma lm2_base_case (hn : 3 ≤ n) {h : Φ} (hh : IsIdempotentElem h)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {U : upperTriangularAlg Φ n S} (hU : U ∈ strictUpperIdeal Φ n S)
    (hφ0 : φ (mkLie (diagUnit ⟨0, by omega⟩ h)) = mkLie (diagUnit ⟨0, by omega⟩ h + U)) :
    ∃ g : TauCeti.upperUnitriangularGroup (Fin n) (IdempotentCorner Φ S h hh),
      IsBlockDiagAt ((cornerLieQuotientEquiv φ hh).trans (conjLieQuotient g)) 1 := by
  let S' := IdempotentCorner Φ S h hh
  let i₀ : Fin n := ⟨0, by omega⟩
  let U' : upperTriangularAlg Φ n S' := cornerProject (hh := hh) U
  have hU'_ideal : U' ∈ strictUpperIdeal Φ n S' := fun r ↦ by ext; simp [U', hU r]
  have h0 : cornerLieQuotientEquiv φ hh (mkLie (diagUnit i₀ 1)) = mkLie (diagUnit i₀ 1 + U') := by
    have h1 : φ (mkLie (cornerEmbed (hh := hh) (diagUnit i₀ 1))) = mkLie (diagUnit i₀ h + U) := by
      rw [cornerEmbed_diagUnit, one_mul, hφ0]
    rw [cornerLieQuotientEquiv_mkLie_project φ hh (diagUnit i₀ 1) (diagUnit i₀ h + U) h1]
    congr 1; ext r s
    simp only [map_add, Subalgebra.coe_add, Matrix.add_apply, cornerProject_apply, coe_diagUnit,
      Matrix.single_apply]
    split_ifs with hrs
    · rw [IdempotentCorner.val_add, IdempotentCorner.val_proj, ← map_mul, hh.eq,
        IdempotentCorner.val_add, map_one, IdempotentCorner.val_one]; rfl
    · simp [U']
  obtain ⟨x₀, hx₀_row, hx₀_other, _⟩ := exists_ut_clear_row (h := (1 : Φ))
    (diagUnit i₀ (1 : Φ) + U') i₀ (by simp [i₀, hU'_ideal i₀])
    (fun r hr ↦ by have hri0 : i₀ ≠ r := fun h ↦ hr h.symm; simp [hri0, hU'_ideal r])
    (fun r s hr hs ↦ by
      have hsr : s < r := Fin.lt_def.mpr (by
        have h1 : s.1 ≤ 0 := hs; have h2 : r.1 ≠ 0 := fun h0' ↦ hr (Fin.ext h0'); omega)
      simp [isUpperTriangular_of_mem (diagUnit i₀ (1 : Φ) + U') hsr])
    (fun j _ ↦ by simp)
  refine ⟨x₀, fun i hi ↦ ?_⟩
  have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega); subst hi_eq
  let M' := conjUnitriangular (Φ := Φ) x₀ (diagUnit i₀ (1 : Φ) + U')
  refine ⟨M' - diagUnit i₀ (1 : Φ), ?_, ?_, ?_⟩
  · simp only [LieEquiv.trans_apply, h0, conjLieQuotient_mkLie, M', add_sub_cancel]
  · intro r; rw [Subalgebra.coe_sub, Matrix.sub_apply]
    by_cases hr : r = i₀
    · subst hr
      have hr0 : (M' : Matrix (Fin n) (Fin n) S') i₀ i₀ = 1 := by simpa [M'] using hx₀_row i₀
      rw [hr0]; simp
    · have hri0 : i₀ ≠ r := fun h ↦ hr h.symm
      rw [hx₀_other r r hr]; simp [hri0, hU'_ideal r]
  · intro r s hr
    have hr_eq : r = i₀ := Fin.ext (by dsimp [i₀]; omega); subst hr_eq
    rw [Subalgebra.coe_sub, Matrix.sub_apply, show (M' : Matrix (Fin n) (Fin n) S') i₀ s =
      if s = i₀ then 1 else 0 by simpa [M'] using hx₀_row s, coe_diagUnit, Matrix.single_apply]
    by_cases hs : s = i₀ <;> simp [hs, eq_comm]

private lemma lm2_ind_step_diag {R' S' : Type*} [Ring R'] [Algebra Φ R'] [Ring S'] [Algebra Φ S']
    {φ' : LieQuotient Φ n R' ≃ₗ⁅Φ⁆ LieQuotient Φ n S'}
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    {B₀ Y₀ : upperTriangularAlg Φ n S'}
    (hφ_i₀ : φ' (mkLie (diagUnit ⟨0, by omega⟩ (1 : Φ))) =
      mkLie (diagUnit ⟨0, by omega⟩ (1 : Φ) + B₀))
    (hB₀_ideal : B₀ ∈ strictUpperIdeal Φ n S')
    (hY₀ : φ' (mkLie (diagUnit ⟨t, htn⟩ (1 : Φ))) = mkLie Y₀) :
    ∀ j : Fin n, j ≠ ⟨t, htn⟩ →
      (Y₀ : Matrix (Fin n) (Fin n) S') j j =
        (Y₀ : Matrix (Fin n) (Fin n) S') ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨t, htn⟩
  let M₀ : upperTriangularAlg Φ n S' := diagUnit i₀ (1 : Φ) + B₀
  have h0k : i₀ < k := by simp only [Fin.lt_def, i₀, k]; omega
  intro j hjk
  by_cases hj0 : j = i₀
  · rw [hj0]
  · have hi0j : i₀ < j := Fin.lt_def.mpr (by
      have : j.1 ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0); dsimp [i₀]; omega)
    let Z := strictUnit (Φ := Φ) i₀ j hi0j (1 : S')
    obtain ⟨W, hW⟩ := exists_mkLie (φ'.symm (mkLie Z))
    have hφW : φ' (mkLie W) = mkLie Z := by rw [hW, LieEquiv.apply_symm_apply]
    have hbrR : ⁅⁅W, diagUnit (R := R') i₀ (1 : Φ)⁆, diagUnit (R := R') k (1 : Φ)⁆ =
        strictUnit i₀ k h0k (-(W : Matrix (Fin n) (Fin n) R') i₀ k) := by
      ext r s
      simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_diagUnit_apply,
        diagUnit_mul_apply, one_smul, coe_strictUnit, Matrix.single_apply]
      by_cases hr0 : r = i₀
      · subst hr0
        by_cases hsk : s = k
        · subst hsk; simp [h0k.ne', h0k.ne]
        · by_cases hs0 : s = i₀ <;> simp [hsk, hs0, Ne.symm hsk, h0k.ne, h0k.ne']
      · have hWk0 : (W : Matrix (Fin n) (Fin n) R') k i₀ = 0 := isUpperTriangular_of_mem W h0k
        by_cases hsk : s = k
        · subst hsk; by_cases hrk : r = k <;> simp [h0k.ne, h0k.ne', hr0, hrk, Ne.symm hr0]
        · simp [h0k.ne', hsk, hWk0, Ne.symm hr0]
    have hq_br : φ' (mkLie ⁅⁅W, diagUnit (R := R') i₀ (1 : Φ)⁆, diagUnit (R := R') k (1 : Φ)⁆) =
        mkLie ⁅⁅Z, M₀⁆, Y₀⁆ := by
      rw [LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := R')),
        LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := R')),
        LieEquiv.map_lie, LieEquiv.map_lie, hφW, hφ_i₀, hY₀,
        ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S')),
        ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S'))]
    have hM₀_i₀ : (M₀ : Matrix (Fin n) (Fin n) S') i₀ i₀ = 1 := by simp [M₀, i₀, hB₀_ideal i₀]
    have hM₀_j : (M₀ : Matrix (Fin n) (Fin n) S') j j = 0 := by simp [M₀, hi0j.ne, hB₀_ideal j]
    set R₁ := ⁅M₀, Z⁆ - strictUnit i₀ j hi0j (1 : S')
    have hR₁ : R₁ ∈ strictUpperPow Φ n S' (j.1 + 1) := by
      intro p q hpq
      rw [Subalgebra.coe_sub, Matrix.sub_apply, coe_strictUnit, Matrix.single_apply]
      split_ifs with hpi
      · rcases hpi with ⟨rfl, rfl⟩
        rw [(lie_strictUnit_entry_gen M₀ i₀ j hi0j (1 : S')).1, hM₀_i₀, hM₀_j,
          one_mul, zero_mul, sub_zero, sub_self]
      · rw [sub_zero]
        have hne : (p, q) ≠ (i₀, j) := fun h ↦
          hpi ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        exact (lie_strictUnit_entry_gen M₀ i₀ j hi0j (1 : S')).2 p q
          (by dsimp [i₀] at hpq ⊢; omega) hne
    have hZM₀ : ⁅Z, M₀⁆ = strictUnit i₀ j hi0j (-1 : S') - R₁ := by
      have h1 : ⁅M₀, Z⁆ = strictUnit i₀ j hi0j (1 : S') + R₁ := (add_sub_cancel _ _).symm
      rw [← lie_skew Z M₀, h1, neg_add, strictUnit_neg, sub_eq_add_neg]
    set dY : S' := (Y₀ : Matrix (Fin n) (Fin n) S') i₀ i₀ - (Y₀ : Matrix (Fin n) (Fin n) S') j j
    set R₂ : upperTriangularAlg Φ n S' :=
      ⁅Y₀, strictUnit i₀ j hi0j (-1 : S')⁆ - strictUnit i₀ j hi0j (-dY)
    have hR₂ : R₂ ∈ strictUpperPow Φ n S' (j.1 + 1) := by
      intro p q hpq
      rw [Subalgebra.coe_sub, Matrix.sub_apply, coe_strictUnit, Matrix.single_apply]
      split_ifs with hpi
      · rcases hpi with ⟨rfl, rfl⟩
        rw [(lie_strictUnit_entry_gen Y₀ i₀ j hi0j (-1 : S')).1]
        dsimp [dY]; simp only [mul_neg, mul_one, neg_sub]; abel
      · rw [sub_zero]
        have hne : (p, q) ≠ (i₀, j) := fun h ↦
          hpi ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        exact (lie_strictUnit_entry_gen Y₀ i₀ j hi0j (-1 : S')).2 p q
          (by dsimp [i₀] at hpq ⊢; omega) hne
    have hZMY : ⁅⁅Z, M₀⁆, Y₀⁆ = strictUnit i₀ j hi0j dY - R₂ - ⁅R₁, Y₀⁆ := by
      rw [hZM₀, sub_lie, ← lie_skew (strictUnit i₀ j hi0j (-1 : S')) Y₀]
      have hd2 : ⁅Y₀, strictUnit i₀ j hi0j (-1 : S')⁆ = strictUnit i₀ j hi0j (-dY) + R₂ :=
        (add_sub_cancel _ _).symm
      rw [hd2, neg_add, strictUnit_neg, neg_neg, ← sub_eq_add_neg]
    have hZMY_pow : ⁅⁅Z, M₀⁆, Y₀⁆ ∈ strictUpperPow Φ n S' j.1 := by
      rw [hZMY]
      refine sub_mem (sub_mem (strictUnit_mem_strictUpperPow i₀ j hi0j
        (by dsimp [i₀]; omega) _) (fun p q hpq ↦ hR₂ p q (by omega))) ?_
      have hm := lie_mem_strictUpperPow_left Y₀ hR₁
      rw [← lie_skew Y₀ R₁] at hm
      exact fun p q hpq ↦ (neg_eq_zero.mp (hm p q (by omega)))
    have hRY0 : ((⁅R₁, Y₀⁆ : upperTriangularAlg Φ n S') : Matrix (Fin n) (Fin n) S') i₀ j = 0 := by
      have hm := lie_mem_strictUpperPow_left Y₀ hR₁
      rw [← lie_skew Y₀ R₁] at hm
      exact neg_eq_zero.mp (hm i₀ j (by dsimp [i₀]; omega))
    by_cases hjt : j.1 < t
    · have hR_pow : ⁅⁅W, diagUnit (R := R') i₀ (1 : Φ)⁆, diagUnit (R := R') k (1 : Φ)⁆ ∈
          strictUpperPow Φ n R' t := by
        rw [hbrR]; exact strictUnit_mem_strictUpperPow i₀ k h0k (by dsimp [i₀, k]; omega) _
      rcases isStrictUpperPowElem_map φ' ht1 ⟨_, hR_pow, rfl⟩ with ⟨U, hU, hU_eq⟩
      have heqS : ⁅⁅Z, M₀⁆, Y₀⁆ = U :=
        lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
          (strictUpperPow_le_strictUpperIdeal ht1 hU) (hq_br.symm.trans hU_eq.symm)
      have hent0 : ((⁅⁅Z, M₀⁆, Y₀⁆ : upperTriangularAlg Φ n S') :
          Matrix (Fin n) (Fin n) S') i₀ j = 0 := by
        rw [heqS]; exact hU i₀ j (by dsimp [i₀]; omega)
      rw [hZMY, Subalgebra.coe_sub, Subalgebra.coe_sub, Matrix.sub_apply, Matrix.sub_apply,
        coe_strictUnit, Matrix.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
        hR₂ i₀ j (by dsimp [i₀]; omega), hRY0, sub_zero, sub_zero] at hent0
      exact (sub_eq_zero.mp hent0).symm
    · have hjt' : t + 1 ≤ j.1 := by
        have hne_t : j.1 ≠ t := fun h ↦ hjk (Fin.ext (by dsimp [k]; omega)); omega
      have hback := isStrictUpperPowElem_map φ'.symm (k := t + 1) (by omega)
        ⟨_, fun p q hpq ↦ hZMY_pow p q (by omega), rfl⟩
      rw [← hq_br, LieEquiv.symm_apply_apply] at hback
      rcases hback with ⟨U, hU, hU_eq⟩
      have heqR : ⁅⁅W, diagUnit (R := R') i₀ (1 : Φ)⁆, diagUnit (R := R') k (1 : Φ)⁆ = U :=
        lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
          (strictUpperPow_le_strictUpperIdeal (by omega) hU) hU_eq.symm
      have hW0k : (W : Matrix (Fin n) (Fin n) R') i₀ k = 0 := by
        have hent := congrFun (congrFun (congrArg Subtype.val heqR) i₀) k
        have hk_lt : k.1 < i₀.1 + (t + 1) := by change t < 0 + (t + 1); omega
        rw [hbrR, coe_strictUnit, Matrix.single_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), hU i₀ k hk_lt] at hent
        exact neg_eq_zero.mp hent
      have hbrR0 : ⁅⁅W, diagUnit (R := R') i₀ (1 : Φ)⁆, diagUnit (R := R') k (1 : Φ)⁆ = 0 := by
        rw [hbrR, hW0k, neg_zero, strictUnit_zero]
      have hbrS0 : ⁅⁅Z, M₀⁆, Y₀⁆ = 0 :=
        lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) (zero_mem _)
          (by simp only [← hq_br, hbrR0, map_zero])
      have hent0 := congrFun (congrFun (congrArg Subtype.val hbrS0) i₀) j
      rw [hZMY, Subalgebra.coe_sub, Subalgebra.coe_sub, Matrix.sub_apply, Matrix.sub_apply,
        coe_strictUnit, Matrix.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
        hR₂ i₀ j (by dsimp [i₀]; omega), ZeroMemClass.coe_zero, Matrix.zero_apply, hRY0,
        sub_zero, sub_zero] at hent0
      exact (sub_eq_zero.mp hent0).symm

private lemma lm2_ind_step_top {R' S' : Type*} [Ring R'] [Algebra Φ R'] [Ring S'] [Algebra Φ S']
    {φ' : LieQuotient Φ n R' ≃ₗ⁅Φ⁆ LieQuotient Φ n S'}
    {t : ℕ} (htn : t < n)
    (M_of : Fin n → upperTriangularAlg Φ n S')
    (hM_of_spec : ∀ i : Fin n, i.1 < t →
      φ' (mkLie (diagUnit i (1 : Φ))) = mkLie (M_of i) ∧
      (∀ r s : Fin n, r.1 < t →
        (M_of i : Matrix (Fin n) (Fin n) S') r s = if r = i ∧ s = i then 1 else 0) ∧
      (∀ r s : Fin n, s < r → (M_of i : Matrix (Fin n) (Fin n) S') r s = 0) ∧
      (∃ B ∈ strictUpperIdeal Φ n S', M_of i = diagUnit i (1 : Φ) + B))
    {Y₁ : upperTriangularAlg Φ n S'}
    (hmkY₁ : φ' (mkLie (diagUnit ⟨t, htn⟩ (1 : Φ))) = mkLie Y₁)
    (hY₁_diag0 : ∀ j : Fin n, j ≠ ⟨t, htn⟩ → (Y₁ : Matrix (Fin n) (Fin n) S') j j = 0) :
    ∀ r s : Fin n, r.1 < t → (Y₁ : Matrix (Fin n) (Fin n) S') r s = 0 := by
  let k : Fin n := ⟨t, htn⟩
  have hcomm_M : ∀ i : Fin n, i.1 < t → M_of i * Y₁ = Y₁ * M_of i := fun i hi ↦ by
    have hik_ne : i ≠ k := fun h ↦ by have : i.1 = t := congrArg Fin.val h; omega
    have hR0 : ⁅diagUnit (R := R') i (1 : Φ), diagUnit (R := R') k (1 : Φ)⁆ =
        (0 : upperTriangularAlg Φ n R') := by
      rw [Ring.lie_def, diagUnit_mul_diagUnit, diagUnit_mul_diagUnit,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hik_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hik_ne), sub_self]
    rw [← sub_eq_zero, ← Ring.lie_def]
    refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
      (zero_mem (strictUpperIdeal Φ n S')) ?_
    have h1 := congrArg (φ' ∘ mkLie) hR0
    dsimp only [Function.comp_apply] at h1
    rw [LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := R')), LieEquiv.map_lie,
      (hM_of_spec i hi).1, hmkY₁, ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S'))] at h1
    simpa using h1
  let idxT := Finset.univ.filter (fun i : Fin n ↦ i.1 < t)
  let S_t : upperTriangularAlg Φ n S' := ∑ i ∈ idxT, M_of i
  have hS_t_comm : S_t * Y₁ = Y₁ * S_t := by
    simp only [S_t, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hcomm_M i (Finset.mem_filter.mp hi).2
  have hS_t_top : ∀ r s : Fin n, r.1 < t →
      (S_t : Matrix (Fin n) (Fin n) S') r s = if r = s then 1 else 0 := fun r s hr ↦ by
    rw [ut_sum_coe_apply]
    by_cases hrs : r = s
    · subst hrs; rw [Finset.sum_eq_single r]
      · rw [(hM_of_spec r hr).2.1 r r hr]; simp
      · intro i hi hir
        rw [(hM_of_spec i (Finset.mem_filter.mp hi).2).2.1 r r hr]; simp [Ne.symm hir]
      · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) hmem
    · rw [Finset.sum_eq_zero]; · simp [hrs]
      · intro i hi
        rw [(hM_of_spec i (Finset.mem_filter.mp hi).2).2.1 r s hr, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; exact absurd rfl hrs
  have hM_diag0 : ∀ i : Fin n, i.1 < t → ∀ s : Fin n, s ≠ i →
      (M_of i : Matrix (Fin n) (Fin n) S') s s = 0 := fun i hi s hsi ↦ by
    rcases (hM_of_spec i hi).2.2.2 with ⟨B, hB, hB_eq⟩
    have h1 := congrFun (congrFun (congrArg Subtype.val hB_eq) s) s
    simp only [Subalgebra.coe_add, Matrix.add_apply, coe_diagUnit, Matrix.single_apply, map_one]
      at h1
    have hsi' : ¬(i = s ∧ i = s) := fun h ↦ hsi h.1.symm
    rw [h1, ite_eq_right_iff.mpr (fun h ↦ absurd h hsi'), hB s, add_zero]
  have hS_t_bot : ∀ r s : Fin n, t ≤ r.1 → s ≤ r →
      (S_t : Matrix (Fin n) (Fin n) S') r s = 0 := fun r s hr hsr ↦ by
    rw [ut_sum_coe_apply, Finset.sum_eq_zero]; intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rcases lt_or_eq_of_le hsr with hlt | hsr_eq
    · exact (hM_of_spec i hi').2.2.1 r s hlt
    · rw [hsr_eq]; exact hM_diag0 i hi' r (fun h ↦ by subst h; omega)
  intro r s hr_all
  have hind : ∀ (m : ℕ) (hm : m < n) (r : Fin n), r.1 < t →
      (Y₁ : Matrix (Fin n) (Fin n) S') r ⟨m, hm⟩ = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm r hr
      let s' : Fin n := ⟨m, hm⟩
      change (Y₁ : Matrix (Fin n) (Fin n) S') r s' = 0
      have hent := congrFun (congrFun (congrArg Subtype.val hS_t_comm) r) s'
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Matrix.mul_apply, Matrix.mul_apply] at hent
      have hlhs : (∑ l : Fin n, (S_t : Matrix (Fin n) (Fin n) S') r l *
          (Y₁ : Matrix (Fin n) (Fin n) S') l s') =
          (Y₁ : Matrix (Fin n) (Fin n) S') r s' := by
        rw [Finset.sum_eq_single r]
        · simp [hS_t_top r r hr]
        · intro l _ hlr; simp [hS_t_top r l hr, Ne.symm hlr]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hlhs] at hent
      by_cases hst : m < t
      · by_cases hrs : r = s'
        · rw [← hrs]; exact hY₁_diag0 r (fun h ↦ by have : r.1 = t := congrArg Fin.val h; omega)
        · have hcomm_r := congrFun (congrFun (congrArg Subtype.val (hcomm_M r hr)) r) s'
          rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
            at hcomm_r
          have h1 : (∑ l : Fin n, (M_of r : Matrix (Fin n) (Fin n) S') r l *
              (Y₁ : Matrix (Fin n) (Fin n) S') l s') =
              (Y₁ : Matrix (Fin n) (Fin n) S') r s' := by
            rw [Finset.sum_eq_single r]
            · rw [(hM_of_spec r hr).2.1 r r hr]; simp
            · intro l _ hlr; rw [(hM_of_spec r hr).2.1 r l hr]; simp [hlr]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have h2 : (∑ l : Fin n, (Y₁ : Matrix (Fin n) (Fin n) S') r l *
              (M_of r : Matrix (Fin n) (Fin n) S') l s') = 0 := by
            apply Finset.sum_eq_zero; intro l _
            by_cases hlt : l.1 < t
            · rw [(hM_of_spec r hr).2.1 l s' hlt]
              split_ifs with h1'
              · rcases h1' with ⟨rfl, hsr⟩; exact absurd hsr.symm hrs
              · simp
            · exact mul_eq_zero_of_right _ ((hM_of_spec r hr).2.2.1 l s'
                (Fin.lt_def.mpr (by dsimp [s']; omega)))
          rw [h1, h2] at hcomm_r; exact hcomm_r
      · rw [hent]; apply Finset.sum_eq_zero; intro l _
        by_cases hlt : l.1 < t
        · rw [ih l.1 (by omega) l.2 r hr, zero_mul]
        · by_cases hlm : m ≤ l.1
          · rw [hS_t_bot l s' (not_lt.mp hlt) (Fin.le_def.mpr hlm), mul_zero]
          · have hl_eq : l = ⟨l.1, l.2⟩ := rfl
            rw [hl_eq, ih l.1 (not_le.mp hlm) l.2 r hr, zero_mul]
  exact hind s.1 s.2 r hr_all

private lemma lm2_ind_step_top_and_kk {R' S' : Type*} [Ring R'] [Algebra Φ R']
    [Ring S'] [Algebra Φ S'] (hn : 3 ≤ n)
    {φ' : LieQuotient Φ n R' ≃ₗ⁅Φ⁆ LieQuotient Φ n S'}
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    {B₀ : upperTriangularAlg Φ n S'}
    (hφ_i₀ : φ' (mkLie (diagUnit ⟨0, by omega⟩ (1 : Φ))) =
      mkLie (diagUnit ⟨0, by omega⟩ (1 : Φ) + B₀))
    (hB₀_ideal : B₀ ∈ strictUpperIdeal Φ n S')
    (M_of : Fin n → upperTriangularAlg Φ n S')
    (hM_of_spec : ∀ i : Fin n, i.1 < t →
      φ' (mkLie (diagUnit i (1 : Φ))) = mkLie (M_of i) ∧
      (∀ r s : Fin n, r.1 < t →
        (M_of i : Matrix (Fin n) (Fin n) S') r s = if r = i ∧ s = i then 1 else 0) ∧
      (∀ r s : Fin n, s < r → (M_of i : Matrix (Fin n) (Fin n) S') r s = 0) ∧
      (∃ B ∈ strictUpperIdeal Φ n S', M_of i = diagUnit i (1 : Φ) + B))
    {Y₁ : upperTriangularAlg Φ n S'}
    (hmkY₁ : φ' (mkLie (diagUnit ⟨t, htn⟩ (1 : Φ))) = mkLie Y₁)
    (hY₁_diag0 : ∀ j : Fin n, j ≠ ⟨t, htn⟩ → (Y₁ : Matrix (Fin n) (Fin n) S') j j = 0) :
    (∀ r s : Fin n, r.1 < t → (Y₁ : Matrix (Fin n) (Fin n) S') r s = 0) ∧
    (Y₁ : Matrix (Fin n) (Fin n) S') ⟨t, htn⟩ ⟨t, htn⟩ = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨t, htn⟩
  have h0k : i₀ < k := by simp only [Fin.lt_def, i₀, k]; omega
  let M₀ : upperTriangularAlg Φ n S' := diagUnit i₀ (1 : Φ) + B₀
  have hM₀_i₀ : (M₀ : Matrix (Fin n) (Fin n) S') i₀ i₀ = 1 := by simp [M₀, i₀, hB₀_ideal i₀]
  have hM_diag0 : ∀ i : Fin n, i.1 < t → ∀ s : Fin n, s ≠ i →
      (M_of i : Matrix (Fin n) (Fin n) S') s s = 0 := fun i hi s hsi ↦ by
    rcases (hM_of_spec i hi).2.2.2 with ⟨B, hB, hB_eq⟩
    have h1 := congrFun (congrFun (congrArg Subtype.val hB_eq) s) s
    simp only [Subalgebra.coe_add, Matrix.add_apply, coe_diagUnit, Matrix.single_apply, map_one]
      at h1
    have hsi' : ¬(i = s ∧ i = s) := fun h ↦ hsi h.1.symm
    rw [h1, ite_eq_right_iff.mpr (fun h ↦ absurd h hsi'), hB s, add_zero]
  have hY₁_top : ∀ r s : Fin n, r.1 < t → (Y₁ : Matrix (Fin n) (Fin n) S') r s = 0 :=
    lm2_ind_step_top htn M_of hM_of_spec hmkY₁ hY₁_diag0
  refine ⟨hY₁_top, ?_⟩
  rcases diag_mem_range Y₁ k with ⟨c_k, hc_k⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have hγ_idem : c_k • (1 : S') * (c_k • (1 : S')) = c_k • (1 : S') := by
    by_cases hkn : k = iₙ
    · let Z : upperTriangularAlg Φ n S' := strictUnit (Φ := Φ) i₀ k h0k (1 : S')
      obtain ⟨U, hU, hU_eq⟩ := isDerivedElem_map φ'.symm
        ⟨Z, strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩
      have hφU : φ' (mkLie U) = mkLie Z := by rw [hU_eq, LieEquiv.apply_symm_apply]
      have hM₀Z : ⁅M₀, Z⁆ = Z := by
        have h1 : ⁅diagUnit (R := S') i₀ (1 : Φ), Z⁆ = Z := by
          dsimp [Z]; rw [lie_diagUnit_strictUnit]; simp [h0k.ne]
        have hB₀Z : ⁅B₀, Z⁆ = 0 := by
          apply Subtype.ext; apply Matrix.ext; intro r s
          simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, ZeroMemClass.coe_zero,
            Matrix.zero_apply]
          have hBZ1 : ((B₀ * Z : upperTriangularAlg Φ n S') :
              Matrix (Fin n) (Fin n) S') r s = 0 := by
            rw [Subalgebra.coe_mul, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _
            simp only [Z, coe_strictUnit, Matrix.single_apply]
            split_ifs with h1'
            · rcases h1' with ⟨hl, _⟩
              have hBri0 : (B₀ : Matrix (Fin n) (Fin n) S') r i₀ = 0 := by
                rcases eq_or_lt_of_le (Nat.zero_le r.1) with hr0 | hr0
                · have : r = i₀ := Fin.ext hr0.symm; rw [this, hB₀_ideal i₀]
                · exact isUpperTriangular_of_mem B₀ (Fin.lt_def.mpr (by simp [i₀, hr0]))
              rw [← hl, hBri0, zero_mul]
            · simp
          have hBZ2 : ((Z * B₀ : upperTriangularAlg Φ n S') :
              Matrix (Fin n) (Fin n) S') r s = 0 := by
            rw [Subalgebra.coe_mul, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _
            simp only [Z, coe_strictUnit, Matrix.single_apply]
            split_ifs with h1'
            · rcases h1' with ⟨_, hl⟩
              have hBks : (B₀ : Matrix (Fin n) (Fin n) S') k s = 0 := by
                rcases lt_trichotomy s k with hsk | rfl | hks
                · exact isUpperTriangular_of_mem B₀ hsk
                · exact hB₀_ideal k
                · have : k.1 = n - 1 := congrArg Fin.val hkn; have : k.1 < s.1 := hks; omega
              rw [← hl, hBks, mul_zero]
            · simp
          rw [hBZ1, hBZ2, sub_self]
        dsimp [M₀]; rw [add_lie, h1, hB₀Z, add_zero]
      have hU_id : ⁅diagUnit (R := R') i₀ (1 : Φ), U⁆ = U := by
        refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) hU ?_
        apply φ'.injective
        change φ' (mkLie ⁅diagUnit (R := R') i₀ (1 : Φ), U⁆) = φ' (mkLie U)
        rw [LieHom.map_lie, LieEquiv.map_lie, hφ_i₀, hφU, ← LieHom.map_lie]
        exact congrArg mkLie hM₀Z
      have hU_k_row : ∀ s : Fin n, (U : Matrix (Fin n) (Fin n) R') k s = 0 := fun s ↦ by
        have hent := congrFun (congrFun (congrArg Subtype.val hU_id) k) s
        have hk0 : k ≠ i₀ := h0k.ne'
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
          mul_diagUnit_apply, one_smul, hk0, ↓reduceIte, zero_sub] at hent
        by_cases hsi0 : s = i₀
        · subst hsi0; exact isUpperTriangular_of_mem U h0k
        · simp only [hsi0, ↓reduceIte, neg_zero] at hent; exact hent.symm
      have hU_k_idem : ⁅diagUnit (R := R') k (1 : Φ), ⁅diagUnit (R := R') k (1 : Φ), U⁆⁆ =
          -⁅diagUnit (R := R') k (1 : Φ), U⁆ := by
        have h1 : ∀ r s : Fin n, ((⁅diagUnit (R := R') k (1 : Φ), U⁆ : upperTriangularAlg Φ n R') :
            Matrix (Fin n) (Fin n) R') r s =
            if s = k then -(U : Matrix (Fin n) (Fin n) R') r k else 0 := fun r s ↦ by
          simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
            mul_diagUnit_apply, one_smul, hU_k_row s, ite_self, zero_sub]
          split_ifs <;> simp
        apply Subtype.ext; apply Matrix.ext; intro r s
        conv_lhs => rw [Ring.lie_def]
        rw [Subalgebra.coe_neg, Matrix.neg_apply, Subalgebra.coe_sub, Matrix.sub_apply,
          diagUnit_mul_apply, mul_diagUnit_apply, one_smul, h1, h1, h1]
        by_cases hsk : s = k <;> by_cases hrk : r = k <;> simp [hsk, hrk, hU k]
      have hY₁_Z : ⁅Y₁, ⁅Y₁, Z⁆⁆ = -⁅Y₁, Z⁆ := by
        refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
          (neg_mem (lie_mem_strictUpperIdeal _ _)) ?_
        have hlhs : φ' (mkLie ⁅diagUnit (R := R') k (1 : Φ), ⁅diagUnit (R := R') k (1 : Φ), U⁆⁆) =
            mkLie ⁅Y₁, ⁅Y₁, Z⁆⁆ := by
          rw [LieHom.map_lie, LieHom.map_lie, LieEquiv.map_lie, LieEquiv.map_lie, hmkY₁, hφU,
            ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S')),
            ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S'))]
        have hrhs : φ' (mkLie (-⁅diagUnit (R := R') k (1 : Φ), U⁆)) = mkLie (-⁅Y₁, Z⁆) := by
          rw [map_neg, map_neg, LieHom.map_lie, LieEquiv.map_lie, hmkY₁, hφU,
            ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S')),
            ← map_neg (mkLie (Φ := Φ) (n := n) (R := S'))]
        rw [← hlhs, ← hrhs, hU_k_idem]
      have hent := congrFun (congrFun (congrArg Subtype.val hY₁_Z) i₀) k
      have h00 : (Y₁ : Matrix (Fin n) (Fin n) S') i₀ i₀ = 0 := hY₁_diag0 i₀ h0k.ne
      have h1 : ⁅Y₁, Z⁆ = strictUnit i₀ k h0k (-((Y₁ : Matrix (Fin n) (Fin n) S') k k)) := by
        apply Subtype.ext; apply Matrix.ext; intro r s
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, Z, coe_strictUnit, Matrix.single_apply, one_mul, mul_one]
        by_cases hsk : k = s
        · subst hsk
          by_cases hr0 : i₀ = r
          · subst hr0; simp [h00]
          · have hri0 : i₀ < r := Fin.lt_def.mpr (by
              have : r.1 ≠ 0 := fun h0' ↦ hr0 (Fin.ext (by dsimp [i₀]; omega))
              dsimp [i₀]; omega)
            rw [isUpperTriangular_of_mem Y₁ hri0]; simp [hr0, Ne.symm hr0]
        · by_cases hr0 : i₀ = r
          · subst hr0
            have hsk' : s < k := Fin.lt_def.mpr (by
              have hne_k : s.1 ≠ k.1 := fun h0' ↦ hsk (Fin.ext (by dsimp [k]; omega))
              have hk_eq : k.1 = n - 1 := congrArg Fin.val hkn; omega)
            rw [isUpperTriangular_of_mem Y₁ hsk']; simp [hsk, Ne.symm hsk]
          · simp [hr0, hsk, Ne.symm hr0, Ne.symm hsk]
      rw [h1, Subalgebra.coe_neg, Matrix.neg_apply,
        (lie_strictUnit_entry_gen Y₁ i₀ k h0k (-((Y₁ : Matrix (Fin n) (Fin n) S') k k))).1,
        h00, zero_mul, zero_sub, coe_strictUnit, Matrix.single_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), ← hc_k,
        Algebra.algebraMap_eq_smul_one, mul_neg, neg_neg, neg_neg] at hent
      exact hent
    · have hkiₙ : k < iₙ := by
        change t < n - 1; have : t ≠ n - 1 := fun h0' ↦ hkn (Fin.ext h0'); omega
      let Z' : upperTriangularAlg Φ n S' := strictUnit (Φ := Φ) k iₙ hkiₙ (1 : S')
      obtain ⟨U', hU', hU'_eq⟩ := isDerivedElem_map φ'.symm
        ⟨Z', strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩
      have hφU' : φ' (mkLie U') = mkLie Z' := by rw [hU'_eq, LieEquiv.apply_symm_apply]
      have hcomm_U' : ∀ i (hi : i.1 < t), ⁅diagUnit (R := R') i (1 : Φ), U'⁆ = 0 := fun i hi ↦ by
        refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
          (zero_mem (strictUpperIdeal Φ n R')) ?_
        apply φ'.injective
        change φ' (mkLie ⁅diagUnit (R := R') i (1 : Φ), U'⁆) = φ' 0
        rw [LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := R')), LieEquiv.map_lie,
          (hM_of_spec i hi).1, hφU', map_zero, ← LieHom.map_lie,
          mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper (lie_mem_strictUpperIdeal _ _)]
        apply Subtype.ext; apply Matrix.ext; intro r s
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, Z', one_mul, mul_one, ZeroMemClass.coe_zero, Matrix.zero_apply]
        have h1 : (if s = iₙ then (M_of i : Matrix (Fin n) (Fin n) S') r k else 0) = 0 := by
          split_ifs with hs
          · by_cases hrt : r.1 < t
            · rw [(hM_of_spec i hi).2.1 r k hrt, ite_eq_right_iff]
              rintro ⟨_, hki⟩; have : k.1 = i.1 := congrArg Fin.val hki; dsimp [k] at this; omega
            · rcases eq_or_lt_of_le (not_lt.mp hrt) with hrk_eq | hkr
              · have : r = k := Fin.ext (by dsimp [k]; omega); subst this
                exact hM_diag0 i hi k (fun h ↦ by subst h; omega)
              · exact (hM_of_spec i hi).2.2.1 r k (Fin.lt_def.mpr (by dsimp [k]; omega))
          · rfl
        have h2 : (if r = k then (M_of i : Matrix (Fin n) (Fin n) S') iₙ s else 0) = 0 := by
          split_ifs with hr
          · rcases lt_trichotomy s iₙ with hsi | rfl | his
            · exact (hM_of_spec i hi).2.2.1 iₙ s hsi
            · exact hM_diag0 i hi iₙ (fun h ↦ by have : n - 1 = i.1 := congrArg Fin.val h; omega)
            · have : iₙ.1 < s.1 := his; dsimp [iₙ] at this; omega
          · rfl
        rw [h1, h2, sub_self]
      have hU'_k_col : ∀ r : Fin n, (U' : Matrix (Fin n) (Fin n) R') r k = 0 := fun r ↦ by
        by_cases hrt : r.1 < t
        · have hent := congrFun (congrFun (congrArg Subtype.val (hcomm_U' r hrt)) r) k
          have hrk : k ≠ r := fun h ↦ by have : t = r.1 := congrArg Fin.val h; omega
          simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
            mul_diagUnit_apply, one_smul, ZeroMemClass.coe_zero, Matrix.zero_apply, ↓reduceIte,
            hrk, sub_zero] at hent
          exact hent
        · rcases eq_or_lt_of_le (not_lt.mp hrt) with hrk_eq | hkr
          · have : r = k := Fin.ext (by dsimp [k]; omega); subst this; exact hU' k
          · exact isUpperTriangular_of_mem U' (Fin.lt_def.mpr (by dsimp [k]; omega))
      have hU'_k_idem : ⁅diagUnit (R := R') k (1 : Φ), ⁅diagUnit (R := R') k (1 : Φ), U'⁆⁆ =
          ⁅diagUnit (R := R') k (1 : Φ), U'⁆ := by
        have h1 : ∀ r s : Fin n, ((⁅diagUnit (R := R') k (1 : Φ), U'⁆ : upperTriangularAlg Φ n R') :
            Matrix (Fin n) (Fin n) R') r s =
            if r = k then (U' : Matrix (Fin n) (Fin n) R') k s else 0 := fun r s ↦ by
          simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
            mul_diagUnit_apply, one_smul, hU'_k_col r, ite_self, sub_zero]
        apply Subtype.ext; apply Matrix.ext; intro r s
        conv_lhs => rw [Ring.lie_def]
        rw [Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply, mul_diagUnit_apply,
          one_smul, h1, h1, h1]
        by_cases hrk : r = k <;> by_cases hsk : s = k <;> simp [hrk, hsk, hU' k]
      have hY₁_Z' : ⁅Y₁, ⁅Y₁, Z'⁆⁆ = ⁅Y₁, Z'⁆ := by
        refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
          (lie_mem_strictUpperIdeal _ _) ?_
        have h1 := congrArg (φ' ∘ mkLie) hU'_k_idem
        dsimp only [Function.comp_apply] at h1
        rw [LieHom.map_lie, LieHom.map_lie, LieEquiv.map_lie, LieEquiv.map_lie, hmkY₁, hφU',
          ← LieHom.map_lie, ← LieHom.map_lie] at h1
        exact h1
      have hin_diag : (Y₁ : Matrix (Fin n) (Fin n) S') iₙ iₙ = 0 := hY₁_diag0 iₙ (Ne.symm hkn)
      have hent := congrFun (congrFun (congrArg Subtype.val hY₁_Z') k) iₙ
      have h1 : ⁅Y₁, Z'⁆ = strictUnit k iₙ hkiₙ ((Y₁ : Matrix (Fin n) (Fin n) S') k k) := by
        apply Subtype.ext; apply Matrix.ext; intro r s
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, Z', coe_strictUnit, Matrix.single_apply, one_mul, mul_one]
        by_cases hsin : s = iₙ
        · subst hsin
          by_cases hrk : r = k
          · subst hrk; simp [hin_diag]
          · have hYrk : (Y₁ : Matrix (Fin n) (Fin n) S') r k = 0 := by
              by_cases hrt : r.1 < t
              · exact hY₁_top r k hrt
              · exact isUpperTriangular_of_mem Y₁ (Fin.lt_def.mpr (by
                  have : r.1 ≠ t := fun h0' ↦ hrk (Fin.ext (by dsimp [k]; omega))
                  dsimp [k]; omega))
            rw [hYrk]; simp [hrk, Ne.symm hrk]
        · by_cases hrk : r = k
          · subst hrk
            have hsin' : s < iₙ := Fin.lt_def.mpr (by
              have : s.1 ≠ n - 1 := fun h0' ↦ hsin (Fin.ext (by dsimp [iₙ]; omega))
              dsimp [iₙ]; omega)
            rw [isUpperTriangular_of_mem Y₁ hsin']; simp [hsin, Ne.symm hsin]
          · simp [hsin, hrk, Ne.symm hrk, Ne.symm hsin]
      rw [h1, (lie_strictUnit_entry_gen Y₁ k iₙ hkiₙ ((Y₁ : Matrix (Fin n) (Fin n) S') k k)).1,
        hin_diag, zero_mul, sub_zero, coe_strictUnit, Matrix.single_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), ← hc_k,
        Algebra.algebraMap_eq_smul_one] at hent
      exact hent
  let e : Φ := 1 - c_k
  have heY₁ : e • Y₁ ∈ strictUpperIdeal Φ n S' := fun r ↦ by
    rw [Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def]
    by_cases hrk : r = k
    · subst hrk
      simp only [← hc_k, Algebra.algebraMap_eq_smul_one, e, sub_smul, one_smul, sub_mul, one_mul,
        hγ_idem, sub_self]
    · rw [hY₁_diag0 r hrk, mul_zero]
  let Z_R : upperTriangularAlg Φ n R' := strictUnit (Φ := Φ) i₀ k h0k (1 : R')
  have had_pow_R : ∀ (m : ℕ) (hm : 1 ≤ m),
      ((LieAlgebra.ad Φ (upperTriangularAlg Φ n R') (diagUnit k e)) ^ m) Z_R =
      strictUnit i₀ k h0k ((-e) ^ m • (1 : R')) := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · rw [pow_one, LieAlgebra.ad_apply]; dsimp [Z_R]; rw [lie_diagUnit_strictUnit]
        simp [h0k.ne', neg_smul, strictUnit_neg]
      · rw [pow_succ', mul_apply_eq_comp, ih hmpos, LieAlgebra.ad_apply, lie_diagUnit_strictUnit]
        simp only [h0k.ne', ↓reduceIte, zero_sub, smul_smul, pow_succ']
        rw [← strictUnit_neg, ← neg_smul]; congr 2; ring
  have had_comm : ∀ (m : ℕ) (X : upperTriangularAlg Φ n R') (Y : upperTriangularAlg Φ n S'),
      φ' (mkLie X) = mkLie Y →
      φ' (mkLie (((LieAlgebra.ad Φ (upperTriangularAlg Φ n R') (diagUnit k e)) ^ m) X)) =
        mkLie (((LieAlgebra.ad Φ (upperTriangularAlg Φ n S') (e • Y₁)) ^ m) Y) := by
    intro m; induction m with
    | zero => intro X Y hXY; simpa using hXY
    | succ m ih =>
      intro X Y hXY
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
        pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      have hke : φ' (mkLie (diagUnit k e)) = mkLie (e • Y₁) := by
        have h1 : diagUnit (R := R') k e = e • diagUnit k (1 : Φ) := by simp
        rw [h1, map_smul, map_smul, hmkY₁, map_smul]
      rw [LieHom.map_lie, LieEquiv.map_lie, hke, ih X Y hXY, ← LieHom.map_lie]
  obtain ⟨Y_Z, hY_Z⟩ := exists_mkLie (φ' (mkLie Z_R))
  have hqn := had_comm n Z_R Y_Z hY_Z.symm
  rw [had_pow_R n (by omega), ad_pow_eq_zero_of_mem_strictUpperIdeal heY₁ Y_Z, map_zero] at hqn
  have hqR : mkLie (strictUnit (Φ := Φ) i₀ k h0k ((-e) ^ n • (1 : R'))) = 0 :=
    φ'.injective (hqn.trans (map_zero φ').symm)
  have hzeroR : strictUnit (Φ := Φ) i₀ k h0k ((-e) ^ n • (1 : R')) = 0 :=
    (mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper (strictUnit_mem_strictUpperIdeal _ _ _ _)).mp hqR
  have hent0 := congrFun (congrFun (congrArg Subtype.val hzeroR) i₀) k
  rw [coe_strictUnit, Matrix.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
    ZeroMemClass.coe_zero, Matrix.zero_apply] at hent0
  have he1 : e • (1 : S') = 0 := by
    have hre : (-e) ^ n • (1 : R') = 0 := hent0
    have hdiagR0 : diagUnit (R := R') i₀ ((-e) ^ n) = 0 := by
      apply Subtype.ext; apply Matrix.ext; intro r s
      simp only [coe_diagUnit, Matrix.single_apply, ZeroMemClass.coe_zero, Matrix.zero_apply,
        Algebra.algebraMap_eq_smul_one]
      split_ifs <;> [exact hre; rfl]
    have hmkS0 : mkLie ((-e) ^ n • M₀) = 0 := by
      have h1 : φ' (mkLie (diagUnit (R := R') i₀ ((-e) ^ n))) = (-e) ^ n • mkLie M₀ := by
        have h2 : diagUnit (R := R') i₀ ((-e) ^ n) = (-e) ^ n • diagUnit i₀ (1 : Φ) :=
          ((smul_diagUnit ((-e) ^ n) (1 : Φ) i₀).trans (by rw [mul_one])).symm
        rw [h2, map_smul (mkLie (Φ := Φ) (n := n) (R := R')), map_smul φ', hφ_i₀]
      rw [hdiagR0, map_zero, map_zero] at h1; exact h1.symm
    rcases mkLie_eq_zero_iff.mp hmkS0 with ⟨d, hd⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have hd0 : algebraMap Φ S' d = 0 := by
      have h1 := congrFun (congrFun (congrArg Subtype.val hd) i₁) i₁
      rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply_eq, ← Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
        Matrix.smul_apply] at h1
      have hM₀_1 : (M₀ : Matrix (Fin n) (Fin n) S') i₁ i₁ = 0 := by
        rw [Subalgebra.coe_add, Matrix.add_apply, coe_diagUnit, Matrix.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h01), hB₀_ideal i₁, add_zero]
      rw [hM₀_1, smul_zero] at h1; exact h1
    have hse : (-e) ^ n • (1 : S') = 0 := by
      have h1 := congrFun (congrFun (congrArg Subtype.val hd) i₀) i₀
      rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply_eq, ← Algebra.algebraMap_eq_smul_one, hd0, Subalgebra.coe_smul,
        Matrix.smul_apply, hM₀_i₀] at h1
      exact h1.symm
    have he_id : (e • (1 : S')) * (e • (1 : S')) = e • (1 : S') := by
      rw [← Algebra.algebraMap_eq_smul_one]
      have h1 : algebraMap Φ S' e * algebraMap Φ S' e = algebraMap Φ S' e := by
        rw [← map_mul]; simp only [e, mul_sub, sub_mul, one_mul, mul_one, map_sub, map_one,
          map_mul, Algebra.algebraMap_eq_smul_one, hγ_idem]; abel
      exact h1
    have hstep : (-e) • (e • (1 : S')) = (-1 : Φ) • (e • (1 : S')) := by
      have hneg_e : -e = (-1 : Φ) * e := by ring
      calc (-e) • (e • (1 : S')) = (-1 : Φ) • ((e • (1 : S')) * (e • (1 : S'))) := by
            rw [hneg_e, mul_smul, smul_mul_assoc, mul_smul_comm, one_mul]
        _ = (-1 : Φ) • (e • (1 : S')) := by rw [he_id]
    have hmul : ∀ m : ℕ, 1 ≤ m → (-e) ^ m • (1 : S') = (-1 : Φ) ^ m • (e • (1 : S')) := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · simp [neg_smul]
        · rw [pow_succ', mul_smul, ih hmpos, smul_comm (-e), hstep, smul_smul, ← pow_succ]
    have hsign : (-1 : Φ) ^ n • (e • (1 : S')) = 0 := (hmul n (by omega)).symm.trans hse
    calc e • (1 : S') = (-1 : Φ) ^ n • ((-1 : Φ) ^ n • (e • (1 : S'))) := by
          rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      _ = 0 := by rw [hsign, smul_zero]
  rw [← hc_k, Algebra.algebraMap_eq_smul_one]
  have h1 : (1 - c_k) • (1 : S') = 0 := he1
  rw [sub_smul, one_smul, sub_eq_zero] at h1; exact h1.symm

private lemma lm2_ind_step {R' S' : Type*} [Ring R'] [Algebra Φ R'] [Ring S'] [Algebra Φ S']
    (hn : 3 ≤ n) {φ' : LieQuotient Φ n R' ≃ₗ⁅Φ⁆ LieQuotient Φ n S'}
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) (hP : IsBlockDiagAt φ' t) :
    ∃ x : TauCeti.upperUnitriangularGroup (Fin n) S',
      IsBlockDiagAt (φ'.trans (conjLieQuotient x)) (t + 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨t, htn⟩
  obtain ⟨B₀, hφ_i₀, hB₀_ideal, _⟩ := hP i₀ (by dsimp [i₀]; omega)
  obtain ⟨Y₀, hY₀_symm⟩ := exists_mkLie (φ' (mkLie (diagUnit k (1 : Φ))))
  have hY₀ : φ' (mkLie (diagUnit k (1 : Φ))) = mkLie Y₀ := hY₀_symm.symm
  have hY₀_diag := lm2_ind_step_diag ht1 htn hφ_i₀ hB₀_ideal hY₀
  rcases diag_mem_range Y₀ i₀ with ⟨c₀, hc₀⟩
  let Y₁ : upperTriangularAlg Φ n S' := Y₀ - algebraMap Φ (upperTriangularAlg Φ n S') c₀
  have hmkY₁ : φ' (mkLie (diagUnit k (1 : Φ))) = mkLie Y₁ := by
    rw [hY₀, mkLie_eq_iff.mpr ⟨c₀, (sub_sub_cancel Y₀ _).symm⟩]
  have hY₁_diag0 : ∀ j : Fin n, j ≠ k → (Y₁ : Matrix (Fin n) (Fin n) S') j j = 0 := fun j hjk ↦ by
    have h1 : (Y₁ : Matrix (Fin n) (Fin n) S') j j =
        (Y₀ : Matrix (Fin n) (Fin n) S') j j - algebraMap Φ S' c₀ := by
      simp [Y₁, Algebra.algebraMap_eq_smul_one]
    rw [h1, hc₀, hY₀_diag j hjk, sub_self]
  let M_of : Fin n → upperTriangularAlg Φ n S' := fun i ↦
    if hi : i.1 < t then diagUnit i (1 : Φ) + (hP i hi).choose else 0
  have hM_of_spec : ∀ i : Fin n, i.1 < t →
      φ' (mkLie (diagUnit i (1 : Φ))) = mkLie (M_of i) ∧
      (∀ r s : Fin n, r.1 < t →
        (M_of i : Matrix (Fin n) (Fin n) S') r s = if r = i ∧ s = i then 1 else 0) ∧
      (∀ r s : Fin n, s < r → (M_of i : Matrix (Fin n) (Fin n) S') r s = 0) ∧
      (∃ B ∈ strictUpperIdeal Φ n S', M_of i = diagUnit i (1 : Φ) + B) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := (hP i hi).choose_spec
    refine ⟨by simpa [M_of, hi] using h1, fun r s hr ↦ ?_, fun r s hsr ↦ ?_, ?_⟩
    · simp only [M_of, hi, ↓reduceDIte, Subalgebra.coe_add, Matrix.add_apply, coe_diagUnit,
        Matrix.single_apply, map_one, h3 r s hr, add_zero, eq_comm (a := i)]
    · simp only [M_of, hi, ↓reduceDIte]; exact isUpperTriangular_of_mem _ hsr
    · exact ⟨(hP i hi).choose, h2, by simp only [M_of, hi, ↓reduceDIte]⟩
  obtain ⟨hY₁_top, hY₁_kk⟩ := lm2_ind_step_top_and_kk hn ht1 htn hφ_i₀ hB₀_ideal
    M_of hM_of_spec hmkY₁ hY₁_diag0
  obtain ⟨x, hx_row, hx_other, hx_col⟩ := exists_ut_clear_row (h := (1 : Φ)) Y₁ k
    (by simp only [map_one]; exact hY₁_kk) hY₁_diag0
    (fun r s hr hs ↦ by
      by_cases hrt : r.1 < t
      · exact hY₁_top r s hrt
      · have hsr : s < r := Fin.lt_def.mpr (by
          have : s.1 ≤ t := hs
          have : r.1 ≠ t := fun h0' ↦ hr (Fin.ext (by dsimp [k]; omega)); omega)
        exact isUpperTriangular_of_mem Y₁ hsr)
    (fun j _ ↦ by simp)
  refine ⟨x, fun i hi ↦ ?_⟩
  let M_k' := conjUnitriangular (Φ := Φ) x Y₁
  let B_k := M_k' - diagUnit k (1 : Φ)
  have hBk_ideal : B_k ∈ strictUpperIdeal Φ n S' := fun r ↦ by
    rw [Subalgebra.coe_sub, Matrix.sub_apply]
    by_cases hrk : r = k
    · subst hrk
      have h0 : (M_k' : Matrix (Fin n) (Fin n) S') k k = 1 := by simpa [M_k'] using hx_row k
      rw [h0]; simp
    · have hkr : k ≠ r := fun h ↦ hrk h.symm
      rw [hx_other r r hrk, hY₁_diag0 r hrk]; simp [hkr]
  have hBk_top : ∀ r s : Fin n, r.1 < t + 1 →
      (B_k : Matrix (Fin n) (Fin n) S') r s = 0 := fun r s hr ↦ by
    rw [Subalgebra.coe_sub, Matrix.sub_apply]
    by_cases hrk : r = k
    · subst hrk
      have h0 : (M_k' : Matrix (Fin n) (Fin n) S') k s = if s = k then 1 else 0 := by
        simpa [M_k'] using hx_row s
      rw [h0]; by_cases hsk : s = k <;> simp [hsk, eq_comm]
    · have hrt : r.1 < t := by
        have : r.1 ≠ t := fun h0' ↦ hrk (Fin.ext (by dsimp [k]; omega)); omega
      have hkr : k ≠ r := fun h ↦ hrk h.symm
      rw [hx_other r s hrk, hY₁_top r s hrt]; simp [hkr]
  by_cases hik : i = k
  · subst hik; refine ⟨B_k, ?_, hBk_ideal, hBk_top⟩
    simp only [LieEquiv.trans_apply, hmkY₁, conjLieQuotient_mkLie, B_k, M_k', add_sub_cancel]
  · have hit : i.1 < t := by
      have : i.1 ≠ t := fun h0' ↦ hik (Fin.ext (by dsimp [k]; omega)); omega
    have hcomm_Mi : M_of i * Y₁ = Y₁ * M_of i := by
      have hR0 : ⁅diagUnit (R := R') i (1 : Φ), diagUnit (R := R') k (1 : Φ)⁆ =
          (0 : upperTriangularAlg Φ n R') := by
        rw [Ring.lie_def, diagUnit_mul_diagUnit, diagUnit_mul_diagUnit,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hik), sub_self]
      have hS0 : ⁅M_of i, Y₁⁆ = 0 := by
        refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
          (zero_mem (strictUpperIdeal Φ n S')) ?_
        have h1 := congrArg (φ' ∘ mkLie) hR0
        dsimp only [Function.comp_apply] at h1
        rw [LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := R')), LieEquiv.map_lie,
          (hM_of_spec i hit).1, hmkY₁,
          ← LieHom.map_lie (mkLie (Φ := Φ) (n := n) (R := S'))] at h1
        simpa using h1
      exact sub_eq_zero.mp hS0
    obtain ⟨Bi, hBi_ideal, hBi_eq⟩ := (hM_of_spec i hit).2.2.2
    have hM_colk : ∀ r : Fin n, (M_of i : Matrix (Fin n) (Fin n) S') r k = 0 := fun r ↦ by
      by_cases hrt : r.1 < t
      · rw [(hM_of_spec i hit).2.1 r k hrt, ite_eq_right_iff]
        rintro ⟨_, hki⟩; exact absurd hki.symm hik
      · rcases eq_or_lt_of_le (not_lt.mp hrt) with hrk_eq | hkr
        · have : r = k := Fin.ext (by dsimp [k]; omega); subst this
          rw [hBi_eq]; simp [hik, hBi_ideal k]
        · exact (hM_of_spec i hit).2.2.1 r k (Fin.lt_def.mpr (by dsimp [k]; omega))
    obtain ⟨hMi_row, hMi_col⟩ := hx_col (M_of i) hM_colk
    let M_i' := conjUnitriangular (Φ := Φ) x (M_of i)
    let B_i' := M_i' - diagUnit i (1 : Φ)
    have hBi'_ideal : B_i' ∈ strictUpperIdeal Φ n S' := fun r ↦ by
      rw [Subalgebra.coe_sub, Matrix.sub_apply]
      by_cases hrk : r = k
      · subst hrk; rw [hMi_col k]; simp [hik]
      · rw [hMi_row r r hrk, hBi_eq]; simp [hBi_ideal r]
    have hcomm' : M_i' * M_k' = M_k' * M_i' := by simp only [M_i', M_k', ← map_mul, hcomm_Mi]
    have hBi'_row_k : ∀ s : Fin n, (B_i' : Matrix (Fin n) (Fin n) S') k s = 0 := fun s ↦ by
      have hind : ∀ (m : ℕ) (hm : m < n), (M_i' : Matrix (Fin n) (Fin n) S') k ⟨m, hm⟩ = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          let s' : Fin n := ⟨m, hm⟩
          have hent := congrFun (congrFun (congrArg Subtype.val hcomm') k) s'
          rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Matrix.mul_apply, Matrix.mul_apply] at hent
          have hrhs : (∑ l : Fin n, (M_k' : Matrix (Fin n) (Fin n) S') k l *
              (M_i' : Matrix (Fin n) (Fin n) S') l s') =
              (M_i' : Matrix (Fin n) (Fin n) S') k s' := by
            rw [Finset.sum_eq_single k]
            · have h0 : (M_k' : Matrix (Fin n) (Fin n) S') k k = 1 := by
                simpa [M_k'] using hx_row k
              rw [h0, one_mul]
            · intro l _ hlk
              have h0 : (M_k' : Matrix (Fin n) (Fin n) S') k l = 0 := by
                simpa [M_k', hlk] using hx_row l
              rw [h0, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hlhs : (∑ l : Fin n, (M_i' : Matrix (Fin n) (Fin n) S') k l *
              (M_k' : Matrix (Fin n) (Fin n) S') l s') = 0 := by
            apply Finset.sum_eq_zero; intro l _
            rcases lt_trichotomy l k with hlk | rfl | hkl
            · rw [isUpperTriangular_of_mem M_i' hlk, zero_mul]
            · rw [hMi_col k, zero_mul]
            · by_cases hlm : l.1 < m
              · have hl_eq : l = ⟨l.1, l.2⟩ := rfl; rw [hl_eq, ih l.1 hlm l.2, zero_mul]
              · have hlk' : l ≠ k := hkl.ne'
                rw [hx_other l s' hlk']
                rcases eq_or_lt_of_le (not_lt.mp hlm) with hml_eq | hml
                · have hls_eq : l = s' := Fin.ext (by dsimp [s']; omega)
                  subst hls_eq; rw [hY₁_diag0 s' hlk', mul_zero]
                · rw [isUpperTriangular_of_mem Y₁ (Fin.lt_def.mpr (by dsimp [s']; omega)), mul_zero]
          exact (hlhs.symm.trans (hent.trans hrhs)).symm
      rw [Subalgebra.coe_sub, Matrix.sub_apply, hind s.1 s.2, coe_diagUnit, Matrix.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hik), sub_zero]
    refine ⟨B_i', ?_, hBi'_ideal, fun r s hr ↦ ?_⟩
    · simp only [LieEquiv.trans_apply, (hM_of_spec i hit).1, conjLieQuotient_mkLie,
        B_i', M_i', add_sub_cancel]
    · by_cases hrk : r = k
      · subst hrk; exact hBi'_row_k s
      · have hrt : r.1 < t := by
          have : r.1 ≠ t := fun h0' ↦ hrk (Fin.ext (by dsimp [k]; omega)); omega
        rw [Subalgebra.coe_sub, Matrix.sub_apply, hMi_row r s hrk,
          (hM_of_spec i hit).2.1 r s hrt, coe_diagUnit, Matrix.single_apply, map_one]
        by_cases hri : r = i
        · subst hri; by_cases hsr : s = r
          · subst hsr; simp
          · simp [hsr, Ne.symm hsr]
        · simp [hri, Ne.symm hri]

private lemma lm2_unit_action {A B : Type*} [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B]
    (α : LieQuotient Φ n A ≃ₗ⁅Φ⁆ LieQuotient Φ n B)
    (hα_diag : ∀ i : Fin n, α (mkLie (diagUnit i (1 : Φ))) = mkLie (diagUnit i (1 : Φ)))
    (i j : Fin n) (hij : i < j) (a : A) :
    ∃ b : B, α (mkLie (strictUnit (Φ := Φ) i j hij a)) =
      mkLie (strictUnit (Φ := Φ) i j hij b) := by
  obtain ⟨Y, hY, hY_eq⟩ := isDerivedElem_map α
    ⟨strictUnit (Φ := Φ) i j hij a, strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩
  have hbr_i : ⁅diagUnit (R := B) i (1 : Φ), Y⁆ = Y := by
    refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) hY ?_
    have h1 : ⁅diagUnit (R := A) i (1 : Φ), strictUnit (Φ := Φ) i j hij a⁆ =
        strictUnit i j hij a := by rw [lie_diagUnit_strictUnit]; simp [hij.ne]
    have h2 := congrArg (α ∘ mkLie) h1; dsimp only [Function.comp_apply] at h2
    rwa [LieHom.map_lie, LieEquiv.map_lie, hα_diag i, ← hY_eq] at h2
  have hbr_j : ⁅Y, diagUnit (R := B) j (1 : Φ)⁆ = Y := by
    refine lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) hY ?_
    have h1 : ⁅strictUnit (Φ := Φ) i j hij a, diagUnit (R := A) j (1 : Φ)⁆ =
        strictUnit i j hij a := by
      rw [Ring.lie_def, strictUnit_mul_diagUnit, diagUnit_mul_strictUnit]; simp [hij.ne', one_smul]
    have h2 := congrArg (α ∘ mkLie) h1; dsimp only [Function.comp_apply] at h2
    rwa [LieHom.map_lie, LieEquiv.map_lie, hα_diag j, ← hY_eq] at h2
  have hY_col_i : ∀ r : Fin n, (Y : Matrix (Fin n) (Fin n) B) r i = 0 := fun r ↦ by
    have hent := congrFun (congrFun (congrArg Subtype.val hbr_j) r) i
    simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_diagUnit_apply,
      diagUnit_mul_apply, one_smul, hij.ne, ↓reduceIte, zero_sub] at hent
    by_cases hrj : r = j
    · subst hrj; exact isUpperTriangular_of_mem Y hij
    · simp only [hrj, ↓reduceIte, neg_zero] at hent; exact hent.symm
  refine ⟨(Y : Matrix (Fin n) (Fin n) B) i j, ?_⟩
  rw [← hY_eq]; congr 1; ext r s; rw [coe_strictUnit, Matrix.single_apply]
  split_ifs with hrs
  · rcases hrs with ⟨rfl, rfl⟩; rfl
  · by_cases hri : r = i
    · rw [hri]; have hsj : s ≠ j := fun h ↦ hrs ⟨hri.symm, h.symm⟩
      have hent := congrFun (congrFun (congrArg Subtype.val hbr_j) i) s
      simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_diagUnit_apply,
        diagUnit_mul_apply, hsj, ↓reduceIte, hij.ne, zero_sub, neg_zero] at hent
      exact hent.symm
    · by_cases hsi : s = i
      · subst hsi; exact hY_col_i r
      · have hent := congrFun (congrFun (congrArg Subtype.val hbr_i) r) s
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
          mul_diagUnit_apply, hri, hsi, ↓reduceIte, sub_zero] at hent
        exact hent.symm

private lemma lm2_diag_equiv_to_algEquiv {A B : Type*} [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B]
    (hn : 3 ≤ n) (α : LieQuotient Φ n A ≃ₗ⁅Φ⁆ LieQuotient Φ n B)
    (hα_diag : ∀ i : Fin n, α (mkLie (diagUnit i (1 : Φ))) = mkLie (diagUnit i (1 : Φ))) :
    ∃ (ψ : A ≃ₐ[Φ] B) (d : Fin n → Bˣ),
      ∀ M : upperTriangularAlg Φ n A,
        (α.trans (conjDiagLieQuotient d)) (mkLie M) = mkLie (liftAlgHom ψ.toAlgHom M) := by
  have hα_symm_diag : ∀ i : Fin n,
      α.symm (mkLie (diagUnit i (1 : Φ))) = mkLie (diagUnit i (1 : Φ)) := fun i ↦
    α.injective (by
      change α (α.symm (mkLie (diagUnit i (1 : Φ)))) = α (mkLie (diagUnit i (1 : Φ)))
      rw [LieEquiv.apply_symm_apply, hα_diag])
  let χ : (i j : Fin n) → (hij : i < j) → A → B :=
    fun i j hij a ↦ (lm2_unit_action α hα_diag i j hij a).choose
  have hχ_spec : ∀ (i j : Fin n) (hij : i < j) (a : A),
      α (mkLie (strictUnit (Φ := Φ) i j hij a)) =
        mkLie (strictUnit (Φ := Φ) i j hij (χ i j hij a)) :=
    fun i j hij a ↦ (lm2_unit_action α hα_diag i j hij a).choose_spec
  let χ_inv : (i j : Fin n) → (hij : i < j) → B → A :=
    fun i j hij b ↦ (lm2_unit_action α.symm hα_symm_diag i j hij b).choose
  have hχ_inv_spec : ∀ (i j : Fin n) (hij : i < j) (b : B),
      α.symm (mkLie (strictUnit (Φ := Φ) i j hij b)) =
        mkLie (strictUnit (Φ := Φ) i j hij (χ_inv i j hij b)) :=
    fun i j hij b ↦ (lm2_unit_action α.symm hα_symm_diag i j hij b).choose_spec
  have hχ_eq : ∀ (i j : Fin n) (hij : i < j) {b₁ b₂ : B},
      mkLie (strictUnit (Φ := Φ) i j hij b₁) = mkLie (strictUnit (Φ := Φ) i j hij b₂) →
      b₁ = b₂ := fun i j hij b₁ b₂ hmk ↦ by
    have h0 : strictUnit (Φ := Φ) i j hij (b₁ - b₂) = 0 :=
      (mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper (strictUnit_mem_strictUpperIdeal _ _ _ _)).mp
        (by rw [strictUnit_sub, map_sub, hmk, sub_self])
    exact sub_eq_zero.mp (by simpa using congrFun (congrFun (congrArg Subtype.val h0) i) j)
  let hχ_addHom : ∀ (i j : Fin n) (hij : i < j), A →+ B := fun i j hij ↦
    { toFun := χ i j hij
      map_zero' := hχ_eq i j hij (by simp [← hχ_spec])
      map_add' := fun a b ↦ hχ_eq i j hij (by
        rw [← hχ_spec, strictUnit_add, map_add, map_add, hχ_spec, hχ_spec, ← map_add,
          ← strictUnit_add]) }
  have hχ_smul : ∀ (i j : Fin n) (hij : i < j) (c : Φ) (a : A),
      χ i j hij (c • a) = c • χ i j hij a := fun i j hij c a ↦
    hχ_eq i j hij (by
      rw [← hχ_spec, ← smul_strictUnit, map_smul, map_smul, hχ_spec, ← map_smul,
        ← smul_strictUnit])
  have hχ_bij : ∀ (i j : Fin n) (hij : i < j), Function.Bijective (hχ_addHom i j hij) := by
    intro i j hij
    refine Function.bijective_iff_has_inverse.mpr ⟨χ_inv i j hij, fun a ↦ ?_, fun b ↦ ?_⟩
    · have h1 : mkLie (strictUnit (Φ := Φ) i j hij (χ_inv i j hij (χ i j hij a))) =
          mkLie (strictUnit (Φ := Φ) i j hij a) := by
        rw [← hχ_inv_spec, ← hχ_spec, LieEquiv.symm_apply_apply]
      have h0 : strictUnit (Φ := Φ) i j hij (χ_inv i j hij (χ i j hij a) - a) = 0 :=
        (mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper (strictUnit_mem_strictUpperIdeal _ _ _ _)).mp
          (by rw [strictUnit_sub, map_sub, h1, sub_self])
      exact sub_eq_zero.mp (by simpa using congrFun (congrFun (congrArg Subtype.val h0) i) j)
    · exact hχ_eq i j hij (by
        change mkLie (strictUnit i j hij (χ i j hij (χ_inv i j hij b))) = _
        rw [← hχ_spec, ← hχ_inv_spec, LieEquiv.apply_symm_apply])
  have hχ_mul : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k) (a b : A),
      χ i j hij a * χ j k hjk b = χ i k (hij.trans hjk) (a * b) := by
    intro i j k hij hjk a b
    refine hχ_eq i k (hij.trans hjk) ?_
    have hki : k ≠ i := (hij.trans hjk).ne'
    have hR : ⁅strictUnit (Φ := Φ) i j hij a, strictUnit (Φ := Φ) j k hjk b⁆ =
        strictUnit i k (hij.trans hjk) (a * b) := by rw [lie_strictUnit_strictUnit]; simp [hki]
    have hS : ⁅strictUnit (Φ := Φ) i j hij (χ i j hij a),
        strictUnit (Φ := Φ) j k hjk (χ j k hjk b)⁆ =
        strictUnit i k (hij.trans hjk) (χ i j hij a * χ j k hjk b) := by
      rw [lie_strictUnit_strictUnit]; simp [hki]
    rw [← hS, LieHom.map_lie, ← hχ_spec, ← hχ_spec, ← LieEquiv.map_lie, ← LieHom.map_lie, hR,
      hχ_spec]
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have h0n : i₀ < iₙ := by simp only [Fin.lt_def, i₀, iₙ]; omega
  have hsuper_unit : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      IsUnit (χ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) (1 : A)) := fun i hi ↦ by
    let i_next : Fin n := ⟨i.1 + 1, hi⟩
    have hi_lt : i < i_next := Nat.lt_succ_self i.1
    by_cases hlast : i.1 + 1 < n - 1
    · have h_in : i_next < iₙ := by simp only [Fin.lt_def, i_next, iₙ]; omega
      exact (bijective_mul_triple_isUnit (hχ_bij i i_next hi_lt) (hχ_bij i_next iₙ h_in)
        (hχ_bij i iₙ (hi_lt.trans h_in)) (fun a b ↦ hχ_mul i i_next iₙ hi_lt h_in a b)).1
    · have h0i : i₀ < i := by simp only [Fin.lt_def, i₀]; omega
      exact (bijective_mul_triple_isUnit (hχ_bij i₀ i h0i) (hχ_bij i i_next hi_lt)
        (hχ_bij i₀ i_next (h0i.trans hi_lt)) (fun a b ↦ hχ_mul i₀ i i_next h0i hi_lt a b)).2
  let toOneCornerUnit (b : Bˣ) : (IdempotentCorner Φ B 1 IsIdempotentElem.one)ˣ :=
    { val := IdempotentCorner.proj (hh := IsIdempotentElem.one) (b : B)
      inv := IdempotentCorner.proj (hh := IsIdempotentElem.one) ((b⁻¹ : Bˣ) : B)
      val_inv := by ext; simp
      inv_val := by ext; simp }
  let u : (i : Fin n) → (hi : i.1 + 1 < n) →
      (IdempotentCorner Φ B 1 IsIdempotentElem.one)ˣ :=
    fun i hi ↦ toOneCornerUnit (hsuper_unit i hi).unit
  obtain ⟨d, hd⟩ := exists_diag_normalize_superdiag (Φ := Φ) (n := n) (S := B)
    IsIdempotentElem.one u
  let α₂ : LieQuotient Φ n A ≃ₗ⁅Φ⁆ LieQuotient Φ n B := α.trans (conjDiagLieQuotient d)
  let χ₂ : (i j : Fin n) → (hij : i < j) → A → B :=
    fun i j hij a ↦ (d i : B) * χ i j hij a * (((d j)⁻¹ : Bˣ) : B)
  have hχ₂_spec : ∀ (i j : Fin n) (hij : i < j) (a : A),
      α₂ (mkLie (strictUnit (Φ := Φ) i j hij a)) =
        mkLie (strictUnit (Φ := Φ) i j hij (χ₂ i j hij a)) := fun i j hij a ↦ by
    simp only [α₂, LieEquiv.trans_apply, hχ_spec, conjDiagLieQuotient_mkLie]
    congr 2; ext r s
    simp only [conjDiagUnits_apply, coe_strictUnit, Matrix.single_apply, χ₂]
    by_cases hr : i = r <;> by_cases hs : j = s <;> simp [hr, hs]
  have hχ₂_mul : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k) (a b : A),
      χ₂ i j hij a * χ₂ j k hjk b = χ₂ i k (hij.trans hjk) (a * b) := fun i j k hij hjk a b ↦ by
    dsimp [χ₂]
    have hinv : (((d j)⁻¹ : Bˣ) : B) * (d j : B) = 1 := congrArg Units.val (inv_mul_cancel (d j))
    calc (d i : B) * χ i j hij a * (((d j)⁻¹ : Bˣ) : B) *
          ((d j : B) * χ j k hjk b * (((d k)⁻¹ : Bˣ) : B))
        = (d i : B) * χ i j hij a * ((((d j)⁻¹ : Bˣ) : B) * (d j : B)) * χ j k hjk b *
            (((d k)⁻¹ : Bˣ) : B) := by simp only [mul_assoc]
      _ = (d i : B) * (χ i j hij a * χ j k hjk b) * (((d k)⁻¹ : Bˣ) : B) := by
          rw [hinv, mul_one]; simp only [mul_assoc]
      _ = (d i : B) * χ i k (hij.trans hjk) (a * b) * (((d k)⁻¹ : Bˣ) : B) := by rw [hχ_mul]
  have hχ₂_super : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      χ₂ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) (1 : A) = 1 := fun i hi ↦ by
    have h1 := congrFun (congrFun (congrArg Subtype.val (hd i hi)) i) ⟨i.1 + 1, hi⟩
    simpa [χ₂, u, toOneCornerUnit] using h1
  have hχ₂_top_one : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n),
      χ₂ i₀ ⟨m, hmn⟩ (by simp only [Fin.lt_def, i₀]; omega) (1 : A) = 1 := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact hχ₂_super i₀ (by dsimp [i₀]; omega)
    | succ m hm ih =>
      intro hm1n
      have h0m : i₀ < ⟨m, by omega⟩ := by simp only [Fin.lt_def, i₀]; omega
      have hms : (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm1n⟩ := Nat.lt_succ_self m
      rw [← one_mul (1 : A), ← hχ₂_mul i₀ ⟨m, by omega⟩ ⟨m + 1, hm1n⟩ h0m hms,
        ih (by omega), hχ₂_super ⟨m, by omega⟩ hm1n, one_mul]
  let ψ_fun : A → B := χ₂ i₀ iₙ h0n
  have hψ_one : ψ_fun 1 = 1 := hχ₂_top_one (n - 1) (by omega) (by omega)
  have hχ₂_eq_ψ : ∀ (i j : Fin n) (hij : i < j) (a : A), χ₂ i j hij a = ψ_fun a := by
    have h_to_n : ∀ (i : Fin n) (hin : i < iₙ) (a : A), χ₂ i iₙ hin a = ψ_fun a := fun i hin a ↦ by
      by_cases hi0 : i = i₀
      · subst hi0; rfl
      · have h0i : i₀ < i := Fin.lt_def.mpr (by
          have : i.1 ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0); dsimp [i₀]; omega)
        have h1 : χ₂ i₀ i h0i (1 : A) = 1 := hχ₂_top_one i.1 (by dsimp [i₀] at h0i; omega) i.2
        have h2 := hχ₂_mul i₀ i iₙ h0i hin 1 a
        rw [h1, one_mul, one_mul] at h2; exact h2
    intro i j hij a
    by_cases hjn : j = iₙ
    · subst hjn; exact h_to_n i hij a
    · have hjn' : j < iₙ := Fin.lt_def.mpr (by
        have : j.1 ≠ n - 1 := fun h0 ↦ hjn (Fin.ext (by dsimp [iₙ]; omega))
        dsimp [iₙ]; omega)
      have h2 := hχ₂_mul i j iₙ hij hjn' a 1
      rw [h_to_n j hjn' 1, hψ_one, mul_one, mul_one, h_to_n i (hij.trans hjn') a] at h2
      exact h2
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := by simp only [Fin.lt_def, i₀, i₁]; omega
  have h1n : i₁ < iₙ := by simp only [Fin.lt_def, i₁, iₙ]; omega
  let ψ : A ≃ₐ[Φ] B :=
    { toFun := ψ_fun
      invFun := fun b ↦ χ_inv i₀ iₙ h0n ((((d i₀)⁻¹ : Bˣ) : B) * b * (d iₙ : B))
      left_inv := fun a ↦ by
        dsimp [ψ_fun, χ₂]
        have hl : (((d i₀)⁻¹ : Bˣ) : B) * (d i₀ : B) = 1 :=
          congrArg Units.val (inv_mul_cancel (d i₀))
        have hr : (((d iₙ)⁻¹ : Bˣ) : B) * (d iₙ : B) = 1 :=
          congrArg Units.val (inv_mul_cancel (d iₙ))
        have h1 : (((d i₀)⁻¹ : Bˣ) : B) * ((d i₀ : B) * χ i₀ iₙ h0n a *
            (((d iₙ)⁻¹ : Bˣ) : B)) * (d iₙ : B) = χ i₀ iₙ h0n a := by
          simp only [mul_assoc, hr, mul_one]; simp only [← mul_assoc, hl, one_mul]
        rw [h1]
        have h2 : mkLie (strictUnit (Φ := Φ) i₀ iₙ h0n (χ_inv i₀ iₙ h0n (χ i₀ iₙ h0n a))) =
            mkLie (strictUnit (Φ := Φ) i₀ iₙ h0n a) := by
          rw [← hχ_inv_spec, ← hχ_spec, LieEquiv.symm_apply_apply]
        have h3 : strictUnit (Φ := Φ) i₀ iₙ h0n (χ_inv i₀ iₙ h0n (χ i₀ iₙ h0n a) - a) = 0 := by
          have hm := strictUnit_mem_strictUpperIdeal (Φ := Φ) i₀ iₙ h0n
            (χ_inv i₀ iₙ h0n (χ i₀ iₙ h0n a) - a)
          exact (mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper hm).mp
            (by rw [strictUnit_sub, map_sub, h2, sub_self])
        exact sub_eq_zero.mp (by simpa using congrFun (congrFun (congrArg Subtype.val h3) i₀) iₙ)
      right_inv := fun b ↦ by
        dsimp [ψ_fun, χ₂]
        have h1 : χ i₀ iₙ h0n (χ_inv i₀ iₙ h0n ((((d i₀)⁻¹ : Bˣ) : B) * b * (d iₙ : B))) =
            (((d i₀)⁻¹ : Bˣ) : B) * b * (d iₙ : B) :=
          hχ_eq i₀ iₙ h0n (by rw [← hχ_spec, ← hχ_inv_spec, LieEquiv.apply_symm_apply])
        rw [h1]
        have hl : (d i₀ : B) * (((d i₀)⁻¹ : Bˣ) : B) = 1 :=
          congrArg Units.val (mul_inv_cancel (d i₀))
        have hr : (d iₙ : B) * (((d iₙ)⁻¹ : Bˣ) : B) = 1 :=
          congrArg Units.val (mul_inv_cancel (d iₙ))
        simp only [← mul_assoc, hl, one_mul]; simp only [mul_assoc, hr, mul_one]
      map_mul' := fun a b ↦ by
        dsimp [ψ_fun]
        rw [← hχ₂_mul i₀ i₁ iₙ h01 h1n a b, hχ₂_eq_ψ i₀ i₁ h01 a, hχ₂_eq_ψ i₁ iₙ h1n b]
      map_add' := fun a b ↦ by
        dsimp [ψ_fun, χ₂]
        have hadd := (hχ_addHom i₀ iₙ h0n).map_add a b
        change χ i₀ iₙ h0n (a + b) = χ i₀ iₙ h0n a + χ i₀ iₙ h0n b at hadd
        rw [hadd, mul_add, add_mul]
      commutes' := fun c ↦ by
        dsimp [ψ_fun, χ₂]
        rw [Algebra.algebraMap_eq_smul_one, hχ_smul, mul_smul_comm, smul_mul_assoc,
          Algebra.algebraMap_eq_smul_one]
        exact congrArg (c • ·) (show (d i₀ : B) * χ i₀ iₙ h0n 1 * (((d iₙ)⁻¹ : Bˣ) : B) = 1
          from hψ_one) }
  refine ⟨ψ, d, fun M ↦ ?_⟩
  let cM : Fin n → Φ := fun i ↦ (diag_mem_range M i).choose
  have hcM : ∀ i : Fin n, algebraMap Φ A (cM i) = (M : Matrix (Fin n) (Fin n) A) i i :=
    fun i ↦ (diag_mem_range M i).choose_spec
  have hdecomp : M = (∑ i : Fin n, diagUnit i (cM i)) +
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        strictUnit p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
          ((M : Matrix (Fin n) (Fin n) A) p.1.1 p.1.2) := by
    have hid : liftAlgHom (AlgHom.id Φ A) M = M := by ext i j; simp
    simpa [hid] using ut_decomp_sum (AlgHom.id Φ A) M cM hcM
  have hlift : liftAlgHom ψ.toAlgHom M = (∑ i : Fin n, diagUnit i (cM i)) +
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        strictUnit p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
          (ψ ((M : Matrix (Fin n) (Fin n) A) p.1.1 p.1.2)) :=
    ut_decomp_sum ψ.toAlgHom M cM hcM
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hlift]
  have hα_add : ∀ X Y : upperTriangularAlg Φ n A,
      α₂ (mkLie (X + Y)) = α₂ (mkLie X) + α₂ (mkLie Y) := fun X Y ↦ by
    rw [map_add (mkLie (Φ := Φ) (n := n) (R := A)), map_add α₂]
  have hα_sum : ∀ {ι : Type} (T : Finset ι) (f : ι → upperTriangularAlg Φ n A),
      α₂ (mkLie (∑ x ∈ T, f x)) = ∑ x ∈ T, α₂ (mkLie (f x)) := fun T f ↦ by
    rw [map_sum (mkLie (Φ := Φ) (n := n) (R := A)), map_sum α₂]
  rw [hα_add, hα_sum, hα_sum, map_add (mkLie (Φ := Φ) (n := n) (R := B)),
    map_sum (mkLie (Φ := Φ) (n := n) (R := B)), map_sum (mkLie (Φ := Φ) (n := n) (R := B))]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : diagUnit (R := A) i (cM i) = cM i • diagUnit i (1 : Φ) := by simp
    have h2 : diagUnit (R := B) i (cM i) = cM i • diagUnit i (1 : Φ) := by simp
    rw [h1, h2, map_smul (mkLie (Φ := Φ) (n := n) (R := A)),
      map_smul α₂, map_smul (mkLie (Φ := Φ) (n := n) (R := B))]
    simp only [α₂, LieEquiv.trans_apply, hα_diag, conjDiagLieQuotient_mkLie]
    congr 2; ext r s
    simp only [conjDiagUnits_apply, coe_diagUnit, Matrix.single_apply]
    split_ifs with hrs
    · rcases hrs with ⟨rfl, rfl⟩; simp
    · simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 := hχ₂_spec p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
      ((M : Matrix (Fin n) (Fin n) A) p.1.1 p.1.2)
    rwa [hχ₂_eq_ψ] at h1

private noncomputable def liftCornerUT {h : Φ} (hh : IsIdempotentElem h)
    (g : TauCeti.upperUnitriangularGroup (Fin n) (IdempotentCorner Φ S h hh)) :
    TauCeti.upperUnitriangularGroup (Fin n) S :=
  let G_mat : Matrix (Fin n) (Fin n) S :=
    ((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)).map IdempotentCorner.val) +
      algebraMap Φ S (1 - h) • (1 : Matrix (Fin n) (Fin n) S)
  have hG_unit : Matrix.IsUpperUnitriangular G_mat :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨fun i j hij ↦ by
        simp [G_mat, (UpperUnitriangularGroup.isUpperTriangular g) hij,
          Matrix.one_apply_ne (show i ≠ j from hij.ne')],
       fun i ↦ by
        simp only [G_mat, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one,
          UpperUnitriangularGroup.apply_diag g i, IdempotentCorner.val_one]
        rw [← map_add, add_sub_cancel, map_one]⟩
  ⟨hG_unit.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hG_unit⟩

private lemma coe_liftCornerUT {h : Φ} (hh : IsIdempotentElem h)
    (g : TauCeti.upperUnitriangularGroup (Fin n) (IdempotentCorner Φ S h hh)) :
    ((liftCornerUT hh g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
      ((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)).map IdempotentCorner.val) +
        algebraMap Φ S (1 - h) • (1 : Matrix (Fin n) (Fin n) S) :=
  Matrix.IsUpperUnitriangular.coe_toGL _

private lemma idem_comb_mul_aux {h : Φ} (hh : IsIdempotentElem h) (a₁ a₂ b₁ b₂ : S) :
    (algebraMap Φ S h * a₁ + algebraMap Φ S (1 - h) * a₂) *
      (algebraMap Φ S h * b₁ + algebraMap Φ S (1 - h) * b₂) =
      algebraMap Φ S h * (a₁ * b₁) + algebraMap Φ S (1 - h) * (a₂ * b₂) := by
  have horth₁ : algebraMap Φ S h * algebraMap Φ S (1 - h) = 0 := by
    rw [← map_mul, mul_sub, mul_one, hh.eq, sub_self, map_zero]
  have horth₂ : algebraMap Φ S (1 - h) * algebraMap Φ S h = 0 := by
    rw [← map_mul, sub_mul, one_mul, hh.eq, sub_self, map_zero]
  have hsq₁ : algebraMap Φ S h * algebraMap Φ S h = algebraMap Φ S h := by rw [← map_mul, hh.eq]
  have hsq₂ : algebraMap Φ S (1 - h) * algebraMap Φ S (1 - h) = algebraMap Φ S (1 - h) := by
    rw [← map_mul, hh.one_sub.eq]
  have hc1 : a₁ * algebraMap Φ S h = algebraMap Φ S h * a₁ := (Algebra.commutes h a₁).symm
  have hc2 : a₁ * algebraMap Φ S (1 - h) = algebraMap Φ S (1 - h) * a₁ :=
    (Algebra.commutes (1 - h) a₁).symm
  have hc3 : a₂ * algebraMap Φ S h = algebraMap Φ S h * a₂ := (Algebra.commutes h a₂).symm
  have hc4 : a₂ * algebraMap Φ S (1 - h) = algebraMap Φ S (1 - h) * a₂ :=
    (Algebra.commutes (1 - h) a₂).symm
  calc (algebraMap Φ S h * a₁ + algebraMap Φ S (1 - h) * a₂) *
        (algebraMap Φ S h * b₁ + algebraMap Φ S (1 - h) * b₂)
      = (algebraMap Φ S h * (a₁ * algebraMap Φ S h) * b₁ +
          algebraMap Φ S h * (a₁ * algebraMap Φ S (1 - h)) * b₂) +
          (algebraMap Φ S (1 - h) * (a₂ * algebraMap Φ S h) * b₁ +
          algebraMap Φ S (1 - h) * (a₂ * algebraMap Φ S (1 - h)) * b₂) := by noncomm_ring
    _ = ((algebraMap Φ S h * algebraMap Φ S h) * (a₁ * b₁) +
          (algebraMap Φ S h * algebraMap Φ S (1 - h)) * (a₁ * b₂)) +
          ((algebraMap Φ S (1 - h) * algebraMap Φ S h) * (a₂ * b₁) +
          (algebraMap Φ S (1 - h) * algebraMap Φ S (1 - h)) * (a₂ * b₂)) := by
          rw [hc1, hc2, hc3, hc4]; noncomm_ring
    _ = algebraMap Φ S h * (a₁ * b₁) + algebraMap Φ S (1 - h) * (a₂ * b₂) := by
          rw [hsq₁, hsq₂, horth₁, horth₂]; simp

private lemma toRingUnit_inv {h : Φ} {hh : IsIdempotentElem h}
    (u : (IdempotentCorner Φ S h hh)ˣ) :
    (IdempotentCorner.toRingUnit u)⁻¹ = IdempotentCorner.toRingUnit u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right; apply Units.ext
  rw [Units.val_mul, Units.val_one, IdempotentCorner.val_toRingUnit,
    IdempotentCorner.val_toRingUnit]
  exact (IdempotentCorner.toRingUnit u).val_inv

private lemma liftCornerUT_inv {h : Φ} (hh : IsIdempotentElem h)
    (g : TauCeti.upperUnitriangularGroup (Fin n) (IdempotentCorner Φ S h hh)) :
    (liftCornerUT hh g)⁻¹ = liftCornerUT hh g⁻¹ := by
  apply Subtype.ext; rw [Subgroup.coe_inv]; apply inv_eq_of_mul_eq_one_right; apply Units.ext
  rw [Units.val_mul, Units.val_one]
  change ((liftCornerUT hh g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
    ((liftCornerUT hh g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = 1
  rw [coe_liftCornerUT, coe_liftCornerUT]
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ l : Fin n,
      (((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i l).val +
        algebraMap Φ S (1 - h) * (if i = l then 1 else 0)) *
      ((((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) l j).val +
        algebraMap Φ S (1 - h) * (if l = j then 1 else 0)) =
      ((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i l *
        ((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) l j).val +
      algebraMap Φ S (1 - h) * ((if i = l then 1 else 0) * (if l = j then 1 else 0)) := fun l ↦ by
    have hmul := idem_comb_mul_aux (S := S) hh
      ((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i l).val
      (if i = l then 1 else 0)
      (((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) l j).val
      (if l = j then 1 else 0)
    rw [((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i l).mul_val,
      (((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) l j).mul_val,
      ← IdempotentCorner.val_mul] at hmul
    rwa [((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i l *
      ((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) l j).mul_val] at hmul
  simp_rw [hterm, Finset.sum_add_distrib, ← IdempotentCorner.val_sum, ← Finset.mul_sum]
  have hprod : (g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) *
      ((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) = 1 := by
    rw [Subgroup.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hprod_ij : ∑ x : Fin n,
      (g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i x *
      ((g⁻¹).1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) x j =
      (1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i j := by
    rw [← Matrix.mul_apply, hprod]
  have h1_ij : ∑ x : Fin n, (if i = x then (1 : S) else 0) * (if x = j then 1 else 0) =
      (1 : Matrix (Fin n) (Fin n) S) i j := by
    rw [← Matrix.one_mul (1 : Matrix (Fin n) (Fin n) S), Matrix.mul_apply]; simp [Matrix.one_apply]
  rw [hprod_ij, h1_ij]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma cornerEmbed_conj_lift {h : Φ} (hh : IsIdempotentElem h)
    (g : TauCeti.upperUnitriangularGroup (Fin n) (IdempotentCorner Φ S h hh))
    (d : Fin n → (IdempotentCorner Φ S h hh)ˣ)
    (N : upperTriangularAlg Φ n (IdempotentCorner Φ S h hh)) :
    cornerEmbed (hh := hh) (conjUnitriangular (Φ := Φ) g (conjDiagUnits d N)) =
      conjUnitriangular (liftCornerUT hh g)
        (conjDiagUnits (fun i ↦ IdempotentCorner.toRingUnit (d i)) (cornerEmbed (hh := hh) N)) := by
  have hdiag : cornerEmbed (hh := hh) (conjDiagUnits d N) =
      conjDiagUnits (fun i ↦ IdempotentCorner.toRingUnit (d i)) (cornerEmbed (hh := hh) N) := by
    ext i j; simp only [cornerEmbed_apply, conjDiagUnits_apply, toRingUnit_inv,
      IdempotentCorner.val_toRingUnit]
    have h1 : algebraMap Φ S (1 - h) *
        ((N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i j).val = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul,
        ((N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i j).mul_val, sub_self]
    have h2 : (((d i).1 * (N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i j).val) *
        algebraMap Φ S (1 - h) = 0 := by
      rw [map_sub, map_one, mul_sub, mul_one,
        ((d i).1 * (N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i j).val_mul_one,
        sub_self]
    rw [add_mul, h1, add_zero, ← IdempotentCorner.val_mul, mul_add, h2, add_zero,
      IdempotentCorner.val_mul, IdempotentCorner.val_mul]
  rw [← hdiag]; ext i j
  simp only [cornerEmbed_apply, conjUnitriangular_apply, liftCornerUT_inv, coe_liftCornerUT,
    Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  simp_rw [IdempotentCorner.val_sum, Finset.sum_mul, IdempotentCorner.val_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : algebraMap Φ S (1 - h) * (if i = k then (1 : S) else 0) *
      ((conjDiagUnits d N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k l).val = 0 := by
    split_ifs
    · rw [mul_one, map_sub, map_one, sub_mul, one_mul,
        ((conjDiagUnits d N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k l).mul_val,
        sub_self]
    · simp
  have h2 : (((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i k *
      (conjDiagUnits d N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k l).val) *
      (algebraMap Φ S (1 - h) * (if l = j then (1 : S) else 0)) = 0 := by
    split_ifs
    · rw [mul_one, map_sub, map_one, mul_sub, mul_one,
        ((g.1 : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) i k *
          (conjDiagUnits d N : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k l).val_mul_one,
        sub_self]
    · simp
  rw [add_mul, h1, add_zero, ← IdempotentCorner.val_mul, mul_add, h2, add_zero,
    IdempotentCorner.val_mul]

private lemma smul_cornerEmbed_eq {h : Φ} (hh : IsIdempotentElem h)
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
    h • cornerEmbed (hh := hh) X = cornerEmbed (hh := hh) X := by
  ext i j
  rw [Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def, cornerEmbed_apply,
    ((X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j).mul_val]

private lemma lm2_lift_from_corner {h : Φ} (hh : IsIdempotentElem h)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {X_R : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)}
    {Z : upperTriangularAlg Φ n (IdempotentCorner Φ S h hh)}
    (hφ₀_X : cornerLieQuotientEquiv φ hh (mkLie X_R) = mkLie Z) :
    φ (mkLie (cornerEmbed (hh := hh) X_R)) = mkLie (cornerEmbed (hh := hh) Z) := by
  obtain ⟨W, hW_symm⟩ := exists_mkLie (φ (mkLie (cornerEmbed (hh := hh) X_R)))
  have hW : φ (mkLie (cornerEmbed (hh := hh) X_R)) = mkLie W := hW_symm.symm
  have hW_smul : mkLie (h • W) = mkLie W := by
    have h1 : mkLie (h • W) = h • mkLie W := (mkLie (Φ := Φ) (n := n) (R := S)).map_smul h W
    have h2 : mkLie (h • cornerEmbed (hh := hh) X_R) = h • mkLie (cornerEmbed (hh := hh) X_R) :=
      (mkLie (Φ := Φ) (n := n) (R := R)).map_smul h _
    rw [h1, ← hW, ← map_smul φ, ← h2, smul_cornerEmbed_eq]
  have hproj_W : mkLie (cornerProject (hh := hh) W) = mkLie Z := by
    rw [← cornerLieQuotientEquiv_mkLie_project φ hh X_R W hW]; exact hφ₀_X
  rcases mkLie_eq_iff.mp hproj_W with ⟨c, hc⟩
  have hembed_diff : h • W - cornerEmbed (hh := hh) Z =
      algebraMap Φ (upperTriangularAlg Φ n S) (c * h) := by
    ext i j
    have hij := congrArg IdempotentCorner.val (congrFun (congrFun (congrArg Subtype.val hc) i) j)
    rw [Subalgebra.coe_sub, Matrix.sub_apply, IdempotentCorner.val_sub, cornerProject_apply,
      IdempotentCorner.val_proj, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply] at hij
    conv_lhs => rw [Subalgebra.coe_sub, Subalgebra.coe_smul, Matrix.sub_apply, Matrix.smul_apply,
      Algebra.smul_def, cornerEmbed_apply]
    conv_rhs => rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply]
    by_cases heq : i = j
    · subst heq
      simp only [↓reduceIte, Algebra.smul_def, IdempotentCorner.val_algebraMap, mul_one] at hij
      simp only [↓reduceIte]; rw [← hij, Algebra.smul_def, ← map_mul, mul_one]
    · simp only [heq, ↓reduceIte, smul_zero, IdempotentCorner.val_zero] at hij
      simp only [heq, ↓reduceIte, smul_zero]; exact hij.symm
  rw [hW, ← hW_smul, mkLie_eq_iff.mpr ⟨c * h, hembed_diff.symm⟩]

/-- Lemma 2: If $\varphi(e_{11}(h)) \equiv e_{11}(h) \pmod{\mathfrak{A}(S)}$,
then on $hT(R)$ the isomorphism $\varphi$ lifts to $\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}$
for a corner algebra isomorphism $\psi : hR \simeqₐ[\Phi] hS$ and $g_1 \in UT(n, S)$,
$g_2 \in \mathrm{Diag}(S^\times)$. -/
theorem lemma2_corner_iso (hn : 3 ≤ n) {h : Φ} (hh : IsIdempotentElem h)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {U : upperTriangularAlg Φ n S} (hU : U ∈ strictUpperIdeal Φ n S)
    (hφ0 : φ (mkLie (diagUnit ⟨0, by omega⟩ h)) = mkLie (diagUnit ⟨0, by omega⟩ h + U)) :
    ∃ (ψ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
      (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ),
      ∀ M : upperTriangularAlg Φ n R,
        φ (mkLie (h • M)) =
          mkLie (conjUnitriangular g₁ (conjDiagUnits g₂ (liftCornerAlgHom ψ.toAlgHom M))) := by
  let R' := IdempotentCorner Φ R h hh
  let S' := IdempotentCorner Φ S h hh
  let φ₀ := cornerLieQuotientEquiv φ hh
  obtain ⟨g₀, hg₀⟩ := lm2_base_case hn hh φ hU hφ0
  have hind : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      ∃ g : TauCeti.upperUnitriangularGroup (Fin n) S',
        IsBlockDiagAt (φ₀.trans (conjLieQuotient g)) t := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base => intro _; exact ⟨g₀, hg₀⟩
    | succ m hm ih =>
      intro hm1
      obtain ⟨g, hg⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := lm2_ind_step hn hm (by omega) hg
      refine ⟨x * g, ?_⟩
      have heq : φ₀.trans (conjLieQuotient (x * g)) =
          (φ₀.trans (conjLieQuotient g)).trans (conjLieQuotient x) := by
        ext q; exact conjLieQuotient_mul x g (φ₀ q)
      rwa [heq]
  obtain ⟨g', hg'⟩ := hind n (by omega) le_rfl
  let φ₁ : LieQuotient Φ n R' ≃ₗ⁅Φ⁆ LieQuotient Φ n S' := φ₀.trans (conjLieQuotient g')
  have hφ₁_diag : ∀ i : Fin n, φ₁ (mkLie (diagUnit i (1 : Φ))) = mkLie (diagUnit i (1 : Φ)) := by
    intro i; obtain ⟨B, h1, _, h3⟩ := hg' i i.2
    have hB0 : B = 0 := by ext r s; exact congrArg IdempotentCorner.val (h3 r s r.2)
    rw [h1, hB0, add_zero]
  obtain ⟨ψ, d', hψ⟩ := lm2_diag_equiv_to_algEquiv hn φ₁ hφ₁_diag
  let g₁ : TauCeti.upperUnitriangularGroup (Fin n) S := liftCornerUT hh g'⁻¹
  let g₂ : Fin n → Sˣ := fun i ↦ IdempotentCorner.toRingUnit (d' i)⁻¹
  refine ⟨ψ, g₁, g₂, fun M ↦ ?_⟩
  let X_R : upperTriangularAlg Φ n R' := cornerProject (hh := hh) M
  let Z : upperTriangularAlg Φ n S' :=
    conjUnitriangular (Φ := Φ) g'⁻¹ (conjDiagUnits d'⁻¹ (liftAlgHom ψ.toAlgHom X_R))
  have hdiag_cancel : ∀ q : LieQuotient Φ n S',
      conjDiagLieQuotient d'⁻¹ (conjDiagLieQuotient d' q) = q := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H N =>
      change conjDiagLieQuotient d'⁻¹ (conjDiagLieQuotient d' (mkLie N)) = mkLie N
      rw [conjDiagLieQuotient_mkLie, conjDiagLieQuotient_mkLie, ← AlgEquiv.trans_apply,
        ← conjDiagUnits_mul, inv_mul_cancel, conjDiagUnits_one, AlgEquiv.coe_refl, id_eq]
  have hut_cancel : ∀ q : LieQuotient Φ n S',
      conjLieQuotient g'⁻¹ (conjLieQuotient g' q) = q := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H N =>
      change conjLieQuotient g'⁻¹ (conjLieQuotient g' (mkLie N)) = mkLie N
      rw [conjLieQuotient_mkLie, conjLieQuotient_mkLie, ← AlgEquiv.trans_apply,
        ← conjUnitriangular_mul, inv_mul_cancel, conjUnitriangular_one, AlgEquiv.coe_refl, id_eq]
  have hφ₀_X : φ₀ (mkLie X_R) = mkLie Z := by
    have h1 := congrArg (conjDiagLieQuotient d'⁻¹) (hψ X_R)
    simp only [LieEquiv.trans_apply, hdiag_cancel, conjDiagLieQuotient_mkLie] at h1
    have h2 := congrArg (conjLieQuotient g'⁻¹) h1
    dsimp only [φ₁, LieEquiv.trans_apply] at h2
    rw [hut_cancel, conjLieQuotient_mkLie] at h2
    exact h2
  have hembed_Z : cornerEmbed (hh := hh) Z =
      conjUnitriangular g₁ (conjDiagUnits g₂ (liftCornerAlgHom ψ.toAlgHom M)) := by
    have hlift_embed : cornerEmbed (hh := hh) (liftAlgHom ψ.toAlgHom X_R) =
        liftCornerAlgHom ψ.toAlgHom M := by ext i j; rfl
    dsimp [Z, g₁, g₂]; rw [cornerEmbed_conj_lift, hlift_embed]; simp only [Pi.inv_apply]
  rw [← cornerEmbed_cornerProject_eq_smul M, ← hembed_Z]
  exact lm2_lift_from_corner hh φ hφ₀_X

end Lemma2

end Papers.arxiv_2607_06418
