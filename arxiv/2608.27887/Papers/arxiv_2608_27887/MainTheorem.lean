module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_27887.CommonWeightRepresentation
public import Papers.arxiv_2608_27887.KacInterlacing

import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Full Eigenspace Decompositions and Characteristic Polynomials for $\hat{Q}_n, \hat{\hat{Q}}_n$

This module completes Section 3 (`\label{thm:main}`, parts (vi)–(vii)) and the $n = 4$ rhombic
dodecahedron spectrum benchmark of Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on
adjacency spectra for twice punctured hypercubes* (`arXiv:2608.27887v1`):

1. **1-dimensional radial eigenspaces with trivial $S_n$-action**: each root $\mu$ of $L(X)$
   (resp. $M(X)$) yields a $1$-dimensional $\mu$-eigenspace inside $\hat{U}$ (resp. $\hat{\hat{U}}$)
   whose embedding into $\hat{V}$ (resp. $\hat{\hat{V}}$) is pointwise $S_n$-fixed.
2. **Complete eigenspace direct sums, multiplicities, and characteristic polynomials**: full
   decompositions of every $\theta$-eigenspace of $A_{\hat{Q}_n}$ and $A_{\hat{\hat{Q}}_n}$,
   characteristic polynomial factorizations
   $\chi(A_{\hat{Q}_n}) = \prod_{k=1}^{n-1} (X - (n - 2k))^{\binom{n}{k} - 1} \cdot L(X)$ and
   $\chi(A_{\hat{\hat{Q}}_n}) = \prod_{k=1}^{n-1} (X - (n - 2k))^{\binom{n}{k} - 1} \cdot M(X)$,
   exact multiplicities, and the even-$n$ zero-eigenspace $\hat{\hat{V}}_0 \oplus \ker(M)$ of
   dimension $\binom{n}{n/2}$.
3. **Rhombic dodecahedron benchmark ($\hat{\hat{Q}}_4$)**: exact $14$-vertex multiplicity witness
   `(0: 6, ±2: 3, ±2√3: 1)` on `twicePuncturedHypercubeGraph 4`.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **1-dimensional radial eigenspaces**: `hasEigenvalue_puncturedRadialAdjEnd_iff`,
  `finrank_eigenspace_puncturedRadialAdjEnd_of_mem_roots`,
  `map_eigenspace_puncturedRadialAdjEnd_le`,
  `finrank_map_eigenspace_puncturedRadialAdjEnd_of_mem_roots`,
  `permPuncturedCubeSpaceLin_eq_self_of_mem_radial`,
  `permPuncturedCubeSpaceLin_eq_self_of_mem_map_eigenspace`,
  `hasEigenvalue_twicePuncturedRadialAdjEnd_iff`,
  `finrank_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots`,
  `map_eigenspace_twicePuncturedRadialAdjEnd_le`,
  `finrank_map_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots`,
  `permTwicePuncturedCubeSpaceLin_eq_self_of_mem_radial`,
  `permTwicePuncturedCubeSpaceLin_eq_self_of_mem_map_eigenspace`.
- **Full eigenspaces, characteristic polynomials, and multiplicities**:
  `disjoint_common_radial_eigenspace_puncturedHypercubeAdjEnd`,
  `eigenspace_puncturedHypercubeAdjEnd`, `eigenspace_puncturedHypercubeGraph`,
  `disjoint_common_radial_eigenspace_twicePuncturedHypercubeAdjEnd`,
  `eigenspace_twicePuncturedHypercubeAdjEnd`, `eigenspace_twicePuncturedHypercubeGraph`,
  `charpoly_adjMatrix_puncturedHypercubeGraph`, `charpoly_adjMatrix_twicePuncturedHypercubeGraph`,
  `spectrumMultiset_puncturedHypercubeGraph`, `mem_spectrumMultiset_puncturedHypercubeGraph_iff`,
  `spectrumMultiset_twicePuncturedHypercubeGraph`,
  `mem_spectrumMultiset_twicePuncturedHypercubeGraph_iff`,
  `eigenspace_puncturedHypercubeAdjEnd_sub_two_mul`,
  `eigenvalueMultiplicity_puncturedHypercubeGraph_sub_two_mul`,
  `eigenspace_puncturedHypercubeAdjEnd_of_mem_roots`,
  `eigenvalueMultiplicity_puncturedHypercubeGraph_of_mem_roots`,
  `eigenspace_twicePuncturedHypercubeAdjEnd_zero_of_even`,
  `eigenvalueMultiplicity_twicePuncturedHypercubeGraph_zero_of_even`,
  `eigenvalueMultiplicity_twicePuncturedHypercubeGraph_zero_of_odd`,
  `eigenspace_twicePuncturedHypercubeAdjEnd_sub_two_mul_of_ne`,
  `eigenvalueMultiplicity_twicePuncturedHypercubeGraph_sub_two_mul_of_ne`,
  `eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_roots_of_ne_zero`,
  `eigenvalueMultiplicity_twicePuncturedHypercubeGraph_of_mem_roots_of_ne_zero`.
- **Rhombic dodecahedron benchmark**: `rhombicDodecahedron_spectrum_witness`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 1 (lines 183–277, $\hat{\hat{Q}}_4$) and Section 3 (`\label{thm:main}`, parts (vi)–(vii),
lines 584–599 and 628–632).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_27887

open Finset Function Matrix Polynomial SimpleGraph

/-! ### 1. Full Eigenspace Decompositions, Radial 1D Eigenspaces, and Characteristic Polynomials -/

section FullEigenspacesAndCharpolys
private lemma finrank_eigenspace_eq_one_of_splits_of_nodup {M : Type*} [AddCommGroup M]
    [Module ℝ M] [FiniteDimensional ℝ M] {f : Module.End ℝ M}
    (hnd : f.charpoly.roots.Nodup) {μ : ℝ} (hμ : μ ∈ f.charpoly.roots) :
    Module.finrank ℝ (Module.End.eigenspace f μ) = 1 := by
  have hle : Module.finrank ℝ (Module.End.eigenspace f μ) ≤ 1 := by
    have h1 := LinearMap.finrank_eigenspace_le f μ
    have hrm : f.charpoly.rootMultiplicity μ = 1 := by
      rw [← Polynomial.count_roots]; exact Multiset.count_eq_one_of_mem hnd hμ
    omega
  have heig := (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr
    ((Polynomial.mem_roots f.charpoly_monic.ne_zero).mp hμ)
  have hpos : 0 < Module.finrank ℝ (Module.End.eigenspace f μ) :=
    Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp heig))
  omega
private lemma eigenspace_eq_bot_of_notMem_roots_charpoly {M : Type*} [AddCommGroup M]
    [Module ℝ M] [FiniteDimensional ℝ M] {f : Module.End ℝ M} {μ : ℝ}
    (hμ : μ ∉ f.charpoly.roots) : Module.End.eigenspace f μ = ⊥ := by
  by_contra hne
  exact hμ ((Polynomial.mem_roots f.charpoly_monic.ne_zero).mpr
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp (Module.End.hasEigenvalue_iff.mpr hne)))
private lemma eigenspace_eq_sup_of_isCompl {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f : Module.End ℝ M} {p q : Submodule ℝ M} (hpq : IsCompl p q)
    (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) (θ : ℝ) :
    Disjoint (Submodule.map p.subtype (Module.End.eigenspace (f.restrict hp) θ))
        (Submodule.map q.subtype (Module.End.eigenspace (f.restrict hq) θ)) ∧
      Module.End.eigenspace f θ =
        Submodule.map p.subtype (Module.End.eigenspace (f.restrict hp) θ) ⊔
          Submodule.map q.subtype (Module.End.eigenspace (f.restrict hq) θ) := by
  refine ⟨hpq.disjoint.mono (Submodule.map_subtype_le p _) (Submodule.map_subtype_le q _),
    le_antisymm ?_ (sup_le ?_ ?_)⟩
  · intro v hv; rw [Module.End.mem_eigenspace_iff] at hv
    rcases Submodule.mem_sup.mp (hpq.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ p ⊔ q) with
      ⟨a, ha, b, hb, rfl⟩
    have heq : f a - θ • a = θ • b - f b := by
      rw [map_add, smul_add] at hv
      exact sub_eq_iff_eq_add.mpr (by rw [eq_sub_of_add_eq hv]; abel)
    have hinf : f a - θ • a ∈ p ⊓ q :=
      ⟨Submodule.sub_mem p (hp a ha) (p.smul_mem θ ha),
       heq ▸ Submodule.sub_mem q (q.smul_mem θ hb) (hq b hb)⟩
    rw [hpq.inf_eq_bot, Submodule.mem_bot] at hinf
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact ⟨⟨a, ha⟩, Module.End.mem_eigenspace_iff.mpr (Subtype.ext (sub_eq_zero.mp hinf)), rfl⟩
    · exact ⟨⟨b, hb⟩, Module.End.mem_eigenspace_iff.mpr
        (Subtype.ext (sub_eq_zero.mp (heq.symm.trans hinf)).symm), rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu))
  · rintro _ ⟨u, hu, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu))
private lemma charpoly_eq_mul_of_isCompl {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {f : Module.End ℝ M} {p q : Submodule ℝ M} (hpq : IsCompl p q)
    (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) :
    f.charpoly = (f.restrict hp).charpoly * (f.restrict hq).charpoly := by
  let e := Submodule.prodEquivOfIsCompl p q hpq
  have hconj : e.conj ((f.restrict hp).prodMap (f.restrict hq)) = f := by
    ext x; rw [LinearEquiv.conj_apply]
    set uw := e.symm x
    have hx : uw.1.1 + uw.2.1 = x := by simpa [e, uw] using e.apply_symm_apply x
    exact (map_add f uw.1.1 uw.2.1).symm.trans (congrArg f hx)
  conv_lhs => rw [← hconj]
  rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
private lemma charpoly_smul_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (c : ℝ) :
    (c • (1 : Module.End ℝ M)).charpoly = (X - C c) ^ Module.finrank ℝ M := by
  rw [show c • (1 : Module.End ℝ M) = (0 : Module.End ℝ M) - (-c) • 1 by simp,
    LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, map_neg, ← sub_eq_add_neg,
    pow_comp, X_comp]
private lemma isCompl_comap_sup {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a b : Submodule ℝ M} (hab : Disjoint a b) :
    IsCompl (a.comap (a ⊔ b).subtype) (b.comap (a ⊔ b).subtype) := by
  refine IsCompl.of_eq ((Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_) (eq_top_iff.mpr fun u _ ↦ ?_)
  · rcases Submodule.mem_inf.mp hu with ⟨hua, hub⟩
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp hab.eq_bot u.1
      (Submodule.mem_inf.mpr ⟨hua, hub⟩))
  · rcases Submodule.mem_sup.mp u.2 with ⟨x, hx, y, hy, hxy⟩
    rw [show u = ⟨x, Submodule.mem_sup_left hx⟩ + ⟨y, Submodule.mem_sup_right hy⟩ from
      Subtype.ext hxy.symm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
private lemma biSup_eigenspace_and_charpoly {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {f : Module.End ℝ M} {F : ℕ → Submodule ℝ M} {lam : ℕ → ℝ}
    (hind : iSupIndep F) (heig : ∀ k, F k ≤ Module.End.eigenspace f (lam k)) (s : Finset ℕ) :
    ∃ hinv : ∀ x ∈ (⨆ k ∈ s, F k), f x ∈ (⨆ k ∈ s, F k),
      (∀ θ : ℝ,
        Submodule.map (⨆ k ∈ s, F k).subtype (Module.End.eigenspace (f.restrict hinv) θ) =
          ⨆ (k ∈ s) (_ : lam k = θ), F k) ∧
      (f.restrict hinv).charpoly = ∏ k ∈ s, (X - C (lam k)) ^ Module.finrank ℝ (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let W₀ : Submodule ℝ M := ⨆ k ∈ (∅ : Finset ℕ), F k
    have hbot : W₀ = ⊥ := by simp [W₀]
    have hinv₀ : ∀ x ∈ W₀, f x ∈ W₀ := fun x hx ↦ by
      rw [hbot, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
    refine ⟨hinv₀, fun θ ↦ ?_, ?_⟩
    · simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      exact le_antisymm ((Submodule.map_subtype_le W₀ _).trans hbot.le) bot_le
    · have hsub : Subsingleton W₀ := ⟨fun a b ↦ Subtype.ext <| by
        have ha0 : a.1 = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ a.2)
        have hb0 : b.1 = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ b.2)
        rw [ha0, hb0]⟩
      rw [Subsingleton.elim (f.restrict hinv₀) 0, LinearMap.charpoly_zero,
        Module.finrank_zero_of_subsingleton, pow_zero, Finset.prod_empty]
  | @insert a t ha ih =>
    obtain ⟨hinv_t, heig_t, hcp_t⟩ := ih
    let B : Submodule ℝ M := ⨆ k ∈ t, F k
    have hinv_a : ∀ x ∈ F a, f x ∈ F a := fun x hx ↦ by
      rw [Module.End.mem_eigenspace_iff.mp (heig a hx)]; exact (F a).smul_mem (lam a) hx
    have hinv_ins : ∀ x ∈ (⨆ k ∈ insert a t, F k), f x ∈ (⨆ k ∈ insert a t, F k) := by
      simp only [Finset.iSup_insert]; intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hinv_a u hu))
        (Submodule.mem_sup_right (hinv_t v hv))
    have hdisj : Disjoint (F a) B :=
      (hind a).mono_right (iSup₂_le fun k hkt ↦
        le_iSup₂_of_le k (fun hka : k = a ↦ ha (hka ▸ hkt)) le_rfl)
    let W_ins : Submodule ℝ M := ⨆ k ∈ insert a t, F k
    let U : Submodule ℝ M := F a ⊔ B
    have hU_eq : W_ins = U := Finset.iSup_insert a t F
    let P : Submodule ℝ U := (F a).comap U.subtype
    let Q : Submodule ℝ U := B.comap U.subtype
    have hPQ : IsCompl P Q := isCompl_comap_sup hdisj
    let fU : Module.End ℝ U := f.restrict (hU_eq ▸ hinv_ins)
    have hpU : ∀ u ∈ P, fU u ∈ P := fun u hu ↦ hinv_a u.1 hu
    have hqU : ∀ u ∈ Q, fU u ∈ Q := fun u hu ↦ hinv_t u.1 hu
    let eP : P ≃ₗ[ℝ] F a :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun v ↦ ⟨⟨v.1, Submodule.mem_sup_left v.2⟩, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eQ : Q ≃ₗ[ℝ] B :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun v ↦ ⟨⟨v.1, Submodule.mem_sup_right v.2⟩, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hconjP : eP.conj (fU.restrict hpU) = lam a • (1 : Module.End ℝ (F a)) := by
      ext v; exact Module.End.mem_eigenspace_iff.mp (heig a v.2)
    have hconjQ : eQ.conj (fU.restrict hqU) = f.restrict hinv_t := by ext v; rfl
    refine ⟨hinv_ins, fun θ ↦ ?_, ?_⟩
    · have hmap_eq : Submodule.map W_ins.subtype
          (Module.End.eigenspace (f.restrict hinv_ins) θ) =
          Submodule.map U.subtype (Module.End.eigenspace fU θ) := by
        ext x; simp only [Submodule.mem_map, Submodule.coe_subtype]
        refine ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨⟨w.1, hU_eq ▸ w.2⟩, ?_, hwx⟩,
          fun ⟨u, hu, hux⟩ ↦ ⟨⟨u.1, hU_eq.symm ▸ u.2⟩, ?_, hux⟩⟩
        · have hw' : f w.1 = θ • w.1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
          exact Module.End.mem_eigenspace_iff.mpr (Subtype.ext hw')
        · have hu' : f u.1 = θ • u.1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu)
          exact Module.End.mem_eigenspace_iff.mpr (Subtype.ext hu')
      change Submodule.map W_ins.subtype (Module.End.eigenspace (f.restrict hinv_ins) θ) = _
      rw [hmap_eq, (eigenspace_eq_sup_of_isCompl hPQ hpU hqU θ).2, Submodule.map_sup]
      have hleft : Submodule.map U.subtype
          (Submodule.map P.subtype (Module.End.eigenspace (fU.restrict hpU) θ)) =
          ⨆ (_ : lam a = θ), F a := by
        ext x; simp only [Submodule.mem_map, Submodule.coe_subtype]
        by_cases hθ : lam a = θ
        · subst hθ; simp only [iSup_pos]
          refine ⟨fun h ↦ by rcases h with ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact p.2, fun hx ↦ ?_⟩
          exact ⟨⟨x, Submodule.mem_sup_left hx⟩, ⟨⟨⟨x, Submodule.mem_sup_left hx⟩, hx⟩,
            Module.End.mem_eigenspace_iff.mpr (Subtype.ext <| Subtype.ext <|
              Module.End.mem_eigenspace_iff.mp (heig a hx)), rfl⟩, rfl⟩
        · simp only [hθ, iSup_false, Submodule.mem_bot]
          refine ⟨?_, fun hx0 ↦ by subst hx0; exact ⟨0, ⟨0, Submodule.zero_mem _, rfl⟩, rfl⟩⟩
          rintro ⟨_, ⟨p, hp_eig, rfl⟩, rfl⟩
          have h1 : f p.1.1 = θ • p.1.1 :=
            congrArg (fun z : P ↦ z.1.1) (Module.End.mem_eigenspace_iff.mp hp_eig)
          have h2 : f p.1.1 = lam a • p.1.1 := Module.End.mem_eigenspace_iff.mp (heig a p.2)
          have hdiff : (lam a - θ) • p.1.1 = 0 := by rw [sub_smul, ← h2, ← h1, sub_self]
          exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hθ)
      have hright : Submodule.map U.subtype
          (Submodule.map Q.subtype (Module.End.eigenspace (fU.restrict hqU) θ)) =
          ⨆ (k ∈ t) (_ : lam k = θ), F k := by
        rw [← heig_t θ]; ext x; simp only [Submodule.mem_map, Submodule.coe_subtype]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨q, hq_eig, rfl⟩, rfl⟩
          exact ⟨⟨q.1.1, q.2⟩, Module.End.mem_eigenspace_iff.mpr (Subtype.ext <|
            congrArg (fun z : Q ↦ z.1.1) (Module.End.mem_eigenspace_iff.mp hq_eig)), rfl⟩
        · rintro ⟨b, hb_eig, rfl⟩
          have hb_val : f b.1 = θ • b.1 :=
            congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hb_eig)
          exact ⟨⟨b.1, Submodule.mem_sup_right b.2⟩, ⟨⟨⟨b.1, Submodule.mem_sup_right b.2⟩, b.2⟩,
            Module.End.mem_eigenspace_iff.mpr (Subtype.ext <| Subtype.ext hb_val), rfl⟩, rfl⟩
      rw [hleft, hright, Finset.iSup_insert]
    · have hU_cp : (f.restrict hinv_ins).charpoly = fU.charpoly := by
        let eqv : W_ins ≃ₗ[ℝ] U := LinearEquiv.ofEq W_ins U hU_eq
        rw [← show eqv.conj (f.restrict hinv_ins) = fU by ext u; rfl, LinearEquiv.charpoly_conj]
      rw [hU_cp, charpoly_eq_mul_of_isCompl hPQ hpU hqU,
        ← eP.charpoly_conj (fU.restrict hpU), hconjP, charpoly_smul_one,
        ← eQ.charpoly_conj (fU.restrict hqU), hconjQ, hcp_t, Finset.prod_insert ha]
/-- `μ` is an eigenvalue of `puncturedRadialAdjEnd n` iff `μ ∈ (puncturedKacCharpoly n).roots`. -/
theorem hasEigenvalue_puncturedRadialAdjEnd_iff {n : ℕ} {μ : ℝ} :
    Module.End.HasEigenvalue (puncturedRadialAdjEnd n) μ ↔
      μ ∈ (puncturedKacCharpoly n).roots := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_puncturedRadialAdjEnd,
    Polynomial.mem_roots (monic_puncturedKacCharpoly n).ne_zero]
/-- Each root `μ` of `puncturedKacCharpoly n` ($L(X)$) yields a $1$-dimensional eigenspace
of `puncturedRadialAdjEnd n`. -/
theorem finrank_eigenspace_puncturedRadialAdjEnd_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (puncturedKacCharpoly n).roots) :
    Module.finrank ℝ (Module.End.eigenspace (puncturedRadialAdjEnd n) μ) = 1 :=
  finrank_eigenspace_eq_one_of_splits_of_nodup
    (by rw [charpoly_puncturedRadialAdjEnd]; exact nodup_roots_puncturedKacCharpoly n)
    (by rwa [charpoly_puncturedRadialAdjEnd])
/-- Embedding the `θ`-eigenspace of `puncturedRadialAdjEnd n` into `puncturedCubeSpace n`
($\hat{V}$) lands inside the `θ`-eigenspace of `puncturedHypercubeAdjEnd n`. -/
theorem map_eigenspace_puncturedRadialAdjEnd_le {n : ℕ} (θ : ℝ) :
    Submodule.map (puncturedRadialSubspace n).subtype
        (Module.End.eigenspace (puncturedRadialAdjEnd n) θ) ≤
      Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ := by
  rintro _ ⟨u, hu, rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu))
/-- For each root `μ` of `puncturedKacCharpoly n`, the embedded radial `μ`-eigenspace in
`puncturedCubeSpace n` ($\hat{V}$) has dimension `1`. -/
theorem finrank_map_eigenspace_puncturedRadialAdjEnd_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (puncturedKacCharpoly n).roots) :
    Module.finrank ℝ (Submodule.map (puncturedRadialSubspace n).subtype
        (Module.End.eigenspace (puncturedRadialAdjEnd n) μ)) = 1 := by
  rw [Submodule.finrank_map_subtype_eq, finrank_eigenspace_puncturedRadialAdjEnd_of_mem_roots hμ]
/-- Every vector in `puncturedRadialSubspace n` ($\hat{U}$) is $S_n$-fixed. -/
theorem permPuncturedCubeSpaceLin_eq_self_of_mem_radial {n : ℕ} {v : puncturedCubeSpace n}
    (hv : v ∈ puncturedRadialSubspace n) (σ : Equiv.Perm (Fin n)) :
    permPuncturedCubeSpaceLin σ v = v :=
  Subtype.ext (permZModCubeLin_eq_self_of_mem_radialWalshSpace hv σ)
/-- Every vector in the embedded radial `θ`-eigenspace in `puncturedCubeSpace n` is $S_n$-fixed. -/
theorem permPuncturedCubeSpaceLin_eq_self_of_mem_map_eigenspace {n : ℕ} {θ : ℝ}
    {v : puncturedCubeSpace n}
    (hv : v ∈ Submodule.map (puncturedRadialSubspace n).subtype
      (Module.End.eigenspace (puncturedRadialAdjEnd n) θ)) (σ : Equiv.Perm (Fin n)) :
    permPuncturedCubeSpaceLin σ v = v :=
  permPuncturedCubeSpaceLin_eq_self_of_mem_radial (Submodule.map_subtype_le _ _ hv) σ
/-- Eigenvalue characterization for `twicePuncturedRadialAdjEnd n` via $M(X)$ roots. -/
theorem hasEigenvalue_twicePuncturedRadialAdjEnd_iff {n : ℕ} {μ : ℝ} :
    Module.End.HasEigenvalue (twicePuncturedRadialAdjEnd n) μ ↔
      μ ∈ (twicePuncturedKacCharpoly n).roots := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_twicePuncturedRadialAdjEnd,
    Polynomial.mem_roots (monic_twicePuncturedKacCharpoly n).ne_zero]
/-- Each root `μ` of `twicePuncturedKacCharpoly n` ($M(X)$) yields a $1$-dimensional
eigenspace of `twicePuncturedRadialAdjEnd n`. -/
theorem finrank_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (twicePuncturedKacCharpoly n).roots) :
    Module.finrank ℝ (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) μ) = 1 :=
  finrank_eigenspace_eq_one_of_splits_of_nodup
    (by rw [charpoly_twicePuncturedRadialAdjEnd]
        exact nodup_roots_twicePuncturedKacCharpoly n)
    (by rwa [charpoly_twicePuncturedRadialAdjEnd])
/-- Embedding the `θ`-eigenspace of `twicePuncturedRadialAdjEnd n` into
`twicePuncturedCubeSpace n` ($\hat{\hat{V}}$) lands inside the `θ`-eigenspace of
`twicePuncturedHypercubeAdjEnd n`. -/
theorem map_eigenspace_twicePuncturedRadialAdjEnd_le {n : ℕ} (θ : ℝ) :
    Submodule.map (twicePuncturedRadialSubspace n).subtype
        (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) θ) ≤
      Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ := by
  rintro _ ⟨u, hu, rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu))
/-- For each root `μ` of `twicePuncturedKacCharpoly n`, the embedded radial `μ`-eigenspace
in `twicePuncturedCubeSpace n` ($\hat{\hat{V}}$) has dimension `1`. -/
theorem finrank_map_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (twicePuncturedKacCharpoly n).roots) :
    Module.finrank ℝ (Submodule.map (twicePuncturedRadialSubspace n).subtype
        (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) μ)) = 1 := by
  rw [Submodule.finrank_map_subtype_eq,
    finrank_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots hμ]
/-- Every vector in `twicePuncturedRadialSubspace n` ($\hat{\hat{U}}$) is $S_n$-fixed. -/
theorem permTwicePuncturedCubeSpaceLin_eq_self_of_mem_radial {n : ℕ}
    {v : twicePuncturedCubeSpace n} (hv : v ∈ twicePuncturedRadialSubspace n)
    (σ : Equiv.Perm (Fin n)) : permTwicePuncturedCubeSpaceLin σ v = v :=
  Subtype.ext (permZModCubeLin_eq_self_of_mem_radialWalshSpace hv σ)
/-- Every vector in the embedded radial `θ`-eigenspace in $\hat{\hat{V}}$ is $S_n$-fixed. -/
theorem permTwicePuncturedCubeSpaceLin_eq_self_of_mem_map_eigenspace {n : ℕ} {θ : ℝ}
    {v : twicePuncturedCubeSpace n}
    (hv : v ∈ Submodule.map (twicePuncturedRadialSubspace n).subtype
      (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) θ)) (σ : Equiv.Perm (Fin n)) :
    permTwicePuncturedCubeSpaceLin σ v = v :=
  permTwicePuncturedCubeSpaceLin_eq_self_of_mem_radial (Submodule.map_subtype_le _ _ hv) σ
private lemma isCompl_puncturedCommon_radial (n : ℕ) :
    IsCompl (⨆ k ∈ Finset.Ico 1 n, puncturedCommonWeightSpace n k) (puncturedRadialSubspace n) :=
  IsCompl.of_eq (((disjoint_iSup_puncturedCommon_radial n).mono_left
      (iSup₂_le fun k _ ↦ le_iSup _ k)).eq_bot)
    (top_puncturedCubeSpace_eq_iSup_common_sup_radial n).symm
private lemma isCompl_twicePuncturedCommon_radial (n : ℕ) :
    IsCompl (⨆ k ∈ Finset.Ico 1 n, twicePuncturedCommonWeightSpace n k)
      (twicePuncturedRadialSubspace n) :=
  IsCompl.of_eq (((disjoint_iSup_twicePuncturedCommon_radial n).mono_left
      (iSup₂_le fun k _ ↦ le_iSup _ k)).eq_bot)
    (top_twicePuncturedCubeSpace_eq_iSup_common_sup_radial n).symm
/-- Disjointness of the common and radial summands of the `θ`-eigenspace in $\hat{V}$. -/
theorem disjoint_common_radial_eigenspace_puncturedHypercubeAdjEnd (n : ℕ) (θ : ℝ) :
    Disjoint
      (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = θ), puncturedCommonWeightSpace n k)
      (Submodule.map (puncturedRadialSubspace n).subtype
        (Module.End.eigenspace (puncturedRadialAdjEnd n) θ)) :=
  (disjoint_iSup_puncturedCommon_radial n).mono
    (iSup₂_le fun k _ ↦ iSup_le fun _ ↦ le_iSup _ k) (Submodule.map_subtype_le _ _)
/-- **Full eigenspace decomposition for $A_{\hat{Q}_n}$ on $\hat{V}$**. -/
theorem eigenspace_puncturedHypercubeAdjEnd (n : ℕ) (θ : ℝ) :
    Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ =
      (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = θ), puncturedCommonWeightSpace n k) ⊔
        Submodule.map (puncturedRadialSubspace n).subtype
          (Module.End.eigenspace (puncturedRadialAdjEnd n) θ) := by
  obtain ⟨hinv_c, heig_c, _⟩ := biSup_eigenspace_and_charpoly
    (iSupIndep_puncturedCommonWeightSpace n) (puncturedCommonWeightSpace_le_eigenspace n)
    (Finset.Ico 1 n)
  rw [(eigenspace_eq_sup_of_isCompl (isCompl_puncturedCommon_radial n) hinv_c
    (fun _ hg ↦ puncturedHypercubeAdjEnd_mem_puncturedRadialSubspace hg) θ).2, heig_c θ]; rfl
/-- Transported full eigenspace decomposition for `(puncturedHypercubeGraph n).eigenspace θ`. -/
theorem eigenspace_puncturedHypercubeGraph (n : ℕ) (θ : ℝ) :
    (puncturedHypercubeGraph n).eigenspace θ =
      Submodule.map (puncturedCubeSpaceEquiv n).toLinearMap
        (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = θ), puncturedCommonWeightSpace n k) ⊔
      Submodule.map (puncturedCubeSpaceEquiv n).toLinearMap
        (Submodule.map (puncturedRadialSubspace n).subtype
          (Module.End.eigenspace (puncturedRadialAdjEnd n) θ)) := by
  have hmap : (puncturedHypercubeGraph n).eigenspace θ =
      Submodule.map (puncturedCubeSpaceEquiv n).toLinearMap
        (Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ) := by
    ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun hf ↦ ⟨(puncturedCubeSpaceEquiv n).symm f, ?_,
        (puncturedCubeSpaceEquiv n).apply_symm_apply f⟩,
      fun ⟨g, hg, hgf⟩ ↦ hgf ▸ (puncturedCubeSpaceEquiv_mem_eigenspace_iff θ g).mpr hg⟩
    rwa [← puncturedCubeSpaceEquiv_mem_eigenspace_iff, LinearEquiv.apply_symm_apply]
  rw [hmap, eigenspace_puncturedHypercubeAdjEnd, Submodule.map_sup]
/-- Disjointness of the common and radial summands of the `θ`-eigenspace in $\hat{\hat{V}}$. -/
theorem disjoint_common_radial_eigenspace_twicePuncturedHypercubeAdjEnd (n : ℕ) (θ : ℝ) :
    Disjoint
      (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = θ),
        twicePuncturedCommonWeightSpace n k)
      (Submodule.map (twicePuncturedRadialSubspace n).subtype
        (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) θ)) :=
  (disjoint_iSup_twicePuncturedCommon_radial n).mono
    (iSup₂_le fun k _ ↦ iSup_le fun _ ↦ le_iSup _ k) (Submodule.map_subtype_le _ _)
/-- **Full eigenspace decomposition for $A_{\hat{\hat{Q}}_n}$ on $\hat{\hat{V}}$**. -/
theorem eigenspace_twicePuncturedHypercubeAdjEnd (n : ℕ) (θ : ℝ) :
    Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ =
      (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = θ),
          twicePuncturedCommonWeightSpace n k) ⊔
        Submodule.map (twicePuncturedRadialSubspace n).subtype
          (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) θ) := by
  obtain ⟨hinv_c, heig_c, _⟩ := biSup_eigenspace_and_charpoly
    (iSupIndep_twicePuncturedCommonWeightSpace n)
    (twicePuncturedCommonWeightSpace_le_eigenspace n) (Finset.Ico 1 n)
  rw [(eigenspace_eq_sup_of_isCompl (isCompl_twicePuncturedCommon_radial n) hinv_c
    (fun _ hg ↦ twicePuncturedHypercubeAdjEnd_mem_twicePuncturedRadialSubspace hg) θ).2, heig_c θ]
  rfl
/-- Transported full eigenspace decomposition for `twicePuncturedHypercubeGraph n`. -/
theorem eigenspace_twicePuncturedHypercubeGraph (n : ℕ) (θ : ℝ) :
    (twicePuncturedHypercubeGraph n).eigenspace θ =
      Submodule.map (twicePuncturedCubeSpaceEquiv n).toLinearMap
        (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = θ),
          twicePuncturedCommonWeightSpace n k) ⊔
      Submodule.map (twicePuncturedCubeSpaceEquiv n).toLinearMap
        (Submodule.map (twicePuncturedRadialSubspace n).subtype
          (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) θ)) := by
  have hmap : (twicePuncturedHypercubeGraph n).eigenspace θ =
      Submodule.map (twicePuncturedCubeSpaceEquiv n).toLinearMap
        (Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ) := by
    ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun hf ↦ ⟨(twicePuncturedCubeSpaceEquiv n).symm f, ?_,
        (twicePuncturedCubeSpaceEquiv n).apply_symm_apply f⟩,
      fun ⟨g, hg, hgf⟩ ↦ hgf ▸ (twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff θ g).mpr hg⟩
    rwa [← twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff, LinearEquiv.apply_symm_apply]
  rw [hmap, eigenspace_twicePuncturedHypercubeAdjEnd, Submodule.map_sup]
/-- **Characteristic polynomial of the once-punctured hypercube $\hat{Q}_n$**:
$\chi(A_{\hat{Q}_n}) = \left(\prod_{k=1}^{n-1} (X - (n - 2k))^{\binom{n}{k} - 1}\right) L(X)$. -/
theorem charpoly_adjMatrix_puncturedHypercubeGraph (n : ℕ) :
    ((puncturedHypercubeGraph n).adjMatrix ℝ).charpoly =
      (∏ k ∈ Finset.Ico 1 n, (X - C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k - 1)) *
        puncturedKacCharpoly n := by
  have hcp_end : ((puncturedHypercubeGraph n).adjMatrix ℝ).charpoly =
      (puncturedHypercubeAdjEnd n).charpoly := by
    rw [puncturedHypercubeAdjEnd_def, ← Matrix.charpoly_toLin']
    exact (LinearEquiv.charpoly_conj (puncturedCubeSpaceEquiv n).symm _).symm
  obtain ⟨hinv_c, _, hcp_c⟩ := biSup_eigenspace_and_charpoly
    (iSupIndep_puncturedCommonWeightSpace n) (puncturedCommonWeightSpace_le_eigenspace n)
    (Finset.Ico 1 n)
  rw [hcp_end, charpoly_eq_mul_of_isCompl (isCompl_puncturedCommon_radial n) hinv_c
      (fun _ hg ↦ puncturedHypercubeAdjEnd_mem_puncturedRadialSubspace hg),
    hcp_c, ← charpoly_puncturedRadialAdjEnd]
  congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
    rw [finrank_puncturedCommonWeightSpace (Finset.mem_Ico.mp hk).2.le]
/-- **Characteristic polynomial of the twice-punctured hypercube $\hat{\hat{Q}}_n$**:
$\chi(A_{\hat{\hat{Q}}_n}) = \left(\prod_{k=1}^{n-1} (X - (n - 2k))^{\binom{n}{k} - 1}\right) M(X)$.
-/
theorem charpoly_adjMatrix_twicePuncturedHypercubeGraph (n : ℕ) :
    ((twicePuncturedHypercubeGraph n).adjMatrix ℝ).charpoly =
      (∏ k ∈ Finset.Ico 1 n, (X - C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k - 1)) *
        twicePuncturedKacCharpoly n := by
  have hcp_end : ((twicePuncturedHypercubeGraph n).adjMatrix ℝ).charpoly =
      (twicePuncturedHypercubeAdjEnd n).charpoly := by
    rw [twicePuncturedHypercubeAdjEnd_def, ← Matrix.charpoly_toLin']
    exact (LinearEquiv.charpoly_conj (twicePuncturedCubeSpaceEquiv n).symm _).symm
  obtain ⟨hinv_c, _, hcp_c⟩ := biSup_eigenspace_and_charpoly
    (iSupIndep_twicePuncturedCommonWeightSpace n)
    (twicePuncturedCommonWeightSpace_le_eigenspace n) (Finset.Ico 1 n)
  rw [hcp_end, charpoly_eq_mul_of_isCompl (isCompl_twicePuncturedCommon_radial n) hinv_c
      (fun _ hg ↦ twicePuncturedHypercubeAdjEnd_mem_twicePuncturedRadialSubspace hg),
    hcp_c, ← charpoly_twicePuncturedRadialAdjEnd]
  congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
    rw [finrank_twicePuncturedCommonWeightSpace (Finset.mem_Ico.mp hk).2.le]
private lemma roots_prod_common_factors (n : ℕ) :
    (∏ k ∈ Finset.Ico 1 n, (X - C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k - 1)).roots =
      (Finset.Ico 1 n).val.bind fun k ↦
        Multiset.replicate (n.choose k - 1) ((n : ℝ) - 2 * (k : ℝ)) := by
  have hmon : (∏ k ∈ Finset.Ico 1 n,
      (X - C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k - 1)).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _
  rw [Polynomial.roots_prod _ _ hmon.ne_zero]
  exact Multiset.bind_congr fun k _ ↦ by
    rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
private lemma choose_sub_one_pos_of_mem_Ico {n k : ℕ} (hk : k ∈ Finset.Ico 1 n) :
    0 < n.choose k - 1 := by
  obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk; have hpos := Nat.choose_pos hkn.le
  have hne1 : n.choose k ≠ 1 := fun h1 ↦ by
    rcases Nat.choose_eq_one_iff.mp h1 with rfl | rfl <;> omega
  omega
/-- Exact multiset decomposition of `(puncturedHypercubeGraph n).spectrumMultiset`. -/
theorem spectrumMultiset_puncturedHypercubeGraph (n : ℕ) :
    (puncturedHypercubeGraph n).spectrumMultiset =
      ((Finset.Ico 1 n).val.bind fun k ↦
        Multiset.replicate (n.choose k - 1) ((n : ℝ) - 2 * (k : ℝ))) +
      (puncturedKacCharpoly n).roots := by
  have hmon := (monic_prod_of_monic (Finset.Ico 1 n)
    (fun k ↦ (X - C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k - 1))
    fun _ _ ↦ (monic_X_sub_C _).pow _).mul (monic_puncturedKacCharpoly n)
  rw [spectrumMultiset_def, charpoly_adjMatrix_puncturedHypercubeGraph,
    Polynomial.roots_mul hmon.ne_zero, roots_prod_common_factors]
/-- Eigenvalue classification for `puncturedHypercubeGraph n`. -/
theorem mem_spectrumMultiset_puncturedHypercubeGraph_iff {n : ℕ} {θ : ℝ} :
    θ ∈ (puncturedHypercubeGraph n).spectrumMultiset ↔
      (∃ k ∈ Finset.Ico 1 n, θ = (n : ℝ) - 2 * (k : ℝ)) ∨
        θ ∈ (puncturedKacCharpoly n).roots := by
  rw [spectrumMultiset_puncturedHypercubeGraph, Multiset.mem_add, Multiset.mem_bind]
  simp only [Finset.mem_val, Multiset.mem_replicate]
  exact or_congr ⟨fun ⟨k, hk, _, hθ⟩ ↦ ⟨k, hk, hθ⟩,
    fun ⟨k, hk, hθ⟩ ↦ ⟨k, hk, (choose_sub_one_pos_of_mem_Ico hk).ne', hθ⟩⟩ Iff.rfl
/-- Exact multiset decomposition of `(twicePuncturedHypercubeGraph n).spectrumMultiset`. -/
theorem spectrumMultiset_twicePuncturedHypercubeGraph (n : ℕ) :
    (twicePuncturedHypercubeGraph n).spectrumMultiset =
      ((Finset.Ico 1 n).val.bind fun k ↦
        Multiset.replicate (n.choose k - 1) ((n : ℝ) - 2 * (k : ℝ))) +
      (twicePuncturedKacCharpoly n).roots := by
  have hmon := (monic_prod_of_monic (Finset.Ico 1 n)
    (fun k ↦ (X - C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k - 1))
    fun _ _ ↦ (monic_X_sub_C _).pow _).mul (monic_twicePuncturedKacCharpoly n)
  rw [spectrumMultiset_def, charpoly_adjMatrix_twicePuncturedHypercubeGraph,
    Polynomial.roots_mul hmon.ne_zero, roots_prod_common_factors]
/-- Eigenvalue classification for `twicePuncturedHypercubeGraph n`. -/
theorem mem_spectrumMultiset_twicePuncturedHypercubeGraph_iff {n : ℕ} {θ : ℝ} :
    θ ∈ (twicePuncturedHypercubeGraph n).spectrumMultiset ↔
      (∃ k ∈ Finset.Ico 1 n, θ = (n : ℝ) - 2 * (k : ℝ)) ∨
        θ ∈ (twicePuncturedKacCharpoly n).roots := by
  rw [spectrumMultiset_twicePuncturedHypercubeGraph, Multiset.mem_add, Multiset.mem_bind]
  simp only [Finset.mem_val, Multiset.mem_replicate]
  exact or_congr ⟨fun ⟨k, hk, _, hθ⟩ ↦ ⟨k, hk, hθ⟩,
    fun ⟨k, hk, hθ⟩ ↦ ⟨k, hk, (choose_sub_one_pos_of_mem_Ico hk).ne', hθ⟩⟩ Iff.rfl
private lemma iSup_Ico_comap_commonWeightSpace_sub_two_mul {M : Type*} [AddCommGroup M]
    [Module ℝ M] {n : ℕ} (ι : M →ₗ[ℝ] ((Fin n → ZMod 2) → ℝ)) (hι : Function.Injective ι) (k : ℕ) :
    (⨆ (j ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (j : ℝ) = (n : ℝ) - 2 * (k : ℝ)),
        (commonHypercubeWeightSpace n j).comap ι) =
      (commonHypercubeWeightSpace n k).comap ι := by
  refine le_antisymm
    (iSup₂_le fun j _ ↦ iSup_le fun heq ↦ by rw [kacRoot_injective n heq]) ?_
  have hbot_of : commonHypercubeWeightSpace n k = ⊥ →
      (commonHypercubeWeightSpace n k).comap ι = ⊥ := fun hb ↦
    (Submodule.eq_bot_iff _).mpr fun g hg ↦ hι <| by
      rw [map_zero]; exact (Submodule.mem_bot ℝ).mp (hb ▸ hg)
  by_cases hk0 : k = 0
  · subst hk0; rw [hbot_of (commonHypercubeWeightSpace_zero n)]; exact bot_le
  · by_cases hkn : k < n
    · exact le_iSup₂_of_le k (Finset.mem_Ico.mpr ⟨by omega, hkn⟩) (le_iSup_of_le rfl le_rfl)
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hkn) with rfl | hgt
      · rw [hbot_of (commonHypercubeWeightSpace_self n)]; exact bot_le
      · rw [hbot_of (commonHypercubeWeightSpace_eq_bot_of_gt hgt)]; exact bot_le
/-- For `k ≤ n`, the $(n - 2k)$-eigenspace of `puncturedHypercubeAdjEnd n` equals
`puncturedCommonWeightSpace n k` ($\hat{\hat{V}}_{n-2k}$). -/
theorem eigenspace_puncturedHypercubeAdjEnd_sub_two_mul {n k : ℕ} (hk : k ≤ n) :
    Module.End.eigenspace (puncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ)) =
      puncturedCommonWeightSpace n k := by
  rw [eigenspace_puncturedHypercubeAdjEnd]; simp only [puncturedCommonWeightSpace_def]
  rw [iSup_Ico_comap_commonWeightSpace_sub_two_mul (puncturedCubeSpace n).subtype
    (puncturedCubeSpace n).injective_subtype]
  have hkac := mem_roots_kacCharpoly_iff.mpr ⟨k, hk, rfl⟩
  have hnotL : (n : ℝ) - 2 * (k : ℝ) ∉ (puncturedKacCharpoly n).roots := fun hL ↦
    Finset.disjoint_left.mp (disjoint_roots_puncturedKacCharpoly_kacCharpoly n)
      (Multiset.mem_toFinset.mpr hL) (Multiset.mem_toFinset.mpr hkac)
  rw [eigenspace_eq_bot_of_notMem_roots_charpoly (by rwa [charpoly_puncturedRadialAdjEnd]),
    Submodule.map_bot, sup_bot_eq]
/-- For `k ≤ n`, the multiplicity of $n - 2k$ in `puncturedHypercubeGraph n` ($\hat{Q}_n$) equals
$\binom{n}{k} - 1$. -/
theorem eigenvalueMultiplicity_puncturedHypercubeGraph_sub_two_mul {n k : ℕ} (hk : k ≤ n) :
    (puncturedHypercubeGraph n).eigenvalueMultiplicity ((n : ℝ) - 2 * (k : ℝ)) =
      n.choose k - 1 := by
  rw [← finrank_eigenspace_eq_eigenvalueMultiplicity,
    ← (puncturedEigenspaceEquiv n _).finrank_eq,
    eigenspace_puncturedHypercubeAdjEnd_sub_two_mul hk, finrank_puncturedCommonWeightSpace hk]
/-- For every root `μ` of `puncturedKacCharpoly n` ($L(X)$), the `μ`-eigenspace of
`puncturedHypercubeAdjEnd n` coincides with the $1$-dimensional radial `μ`-eigenspace. -/
theorem eigenspace_puncturedHypercubeAdjEnd_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (puncturedKacCharpoly n).roots) :
    Module.End.eigenspace (puncturedHypercubeAdjEnd n) μ =
      Submodule.map (puncturedRadialSubspace n).subtype
        (Module.End.eigenspace (puncturedRadialAdjEnd n) μ) := by
  have hnotK : μ ∉ (kacCharpoly n).roots := fun hK ↦
    Finset.disjoint_left.mp (disjoint_roots_puncturedKacCharpoly_kacCharpoly n)
      (Multiset.mem_toFinset.mpr hμ) (Multiset.mem_toFinset.mpr hK)
  have hbot : (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = μ),
      puncturedCommonWeightSpace n k) = ⊥ :=
    le_antisymm (iSup₂_le fun k hk ↦ iSup_le fun heq ↦ (hnotK (mem_roots_kacCharpoly_iff.mpr
      ⟨k, (Finset.mem_Ico.mp hk).2.le, heq.symm⟩)).elim) bot_le
  rw [eigenspace_puncturedHypercubeAdjEnd, hbot, bot_sup_eq]
/-- Every root `μ` of $L(X)$ has eigenvalue multiplicity `1` in `puncturedHypercubeGraph n`. -/
theorem eigenvalueMultiplicity_puncturedHypercubeGraph_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (puncturedKacCharpoly n).roots) :
    (puncturedHypercubeGraph n).eigenvalueMultiplicity μ = 1 := by
  rw [← finrank_eigenspace_eq_eigenvalueMultiplicity, ← (puncturedEigenspaceEquiv n μ).finrank_eq,
    eigenspace_puncturedHypercubeAdjEnd_of_mem_roots hμ,
    finrank_map_eigenspace_puncturedRadialAdjEnd_of_mem_roots hμ]
/-- For every root `μ` of $L(X)$, the `μ`-eigenspace in $\hat{V}$ is $S_n$-fixed. -/
theorem permPuncturedCubeSpaceLin_eq_self_of_mem_eigenspace_of_mem_roots {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (puncturedKacCharpoly n).roots) {v : puncturedCubeSpace n}
    (hv : v ∈ Module.End.eigenspace (puncturedHypercubeAdjEnd n) μ) (σ : Equiv.Perm (Fin n)) :
    permPuncturedCubeSpaceLin σ v = v := by
  rw [eigenspace_puncturedHypercubeAdjEnd_of_mem_roots hμ] at hv
  exact permPuncturedCubeSpaceLin_eq_self_of_mem_map_eigenspace hv σ
/-- Direct-sum decomposition of the $(n - 2k)$-eigenspace of `twicePuncturedHypercubeAdjEnd n`. -/
theorem eigenspace_twicePuncturedHypercubeAdjEnd_sub_two_mul (n k : ℕ) :
    Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ)) =
      twicePuncturedCommonWeightSpace n k ⊔
        Submodule.map (twicePuncturedRadialSubspace n).subtype
          (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) ((n : ℝ) - 2 * (k : ℝ))) := by
  rw [eigenspace_twicePuncturedHypercubeAdjEnd]; simp only [twicePuncturedCommonWeightSpace_def]
  rw [iSup_Ico_comap_commonWeightSpace_sub_two_mul (twicePuncturedCubeSpace n).subtype
    (twicePuncturedCubeSpace n).injective_subtype]
/-- Disjointness of `twicePuncturedCommonWeightSpace n k` and the radial $(n - 2k)$-eigenspace. -/
theorem disjoint_twicePuncturedCommonWeightSpace_map_eigenspace (n k : ℕ) :
    Disjoint (twicePuncturedCommonWeightSpace n k)
      (Submodule.map (twicePuncturedRadialSubspace n).subtype
        (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) ((n : ℝ) - 2 * (k : ℝ)))) :=
  (disjoint_iSup_twicePuncturedCommon_radial n).mono
    (le_iSup (twicePuncturedCommonWeightSpace n) k) (Submodule.map_subtype_le _ _)
/-- **Even-$n$ zero-eigenspace decomposition for $A_{\hat{\hat{Q}}_n}$** ($\hat{\hat{V}}_0 \oplus$
radial $0$-eigenspace). -/
theorem eigenspace_twicePuncturedHypercubeAdjEnd_zero_of_even {n : ℕ} (heven : Even n) :
    Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) 0 =
      twicePuncturedCommonWeightSpace n (n / 2) ⊔
        Submodule.map (twicePuncturedRadialSubspace n).subtype
          (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) 0) := by
  have hz : (n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ) = 0 := by
    rcases heven with ⟨m, rfl⟩; rw [show (m + m) / 2 = m by omega]; push_cast; ring
  rw [← hz, eigenspace_twicePuncturedHypercubeAdjEnd_sub_two_mul]
/-- Disjointness of the two summands in the zero-eigenspace of `twicePuncturedHypercubeAdjEnd n`. -/
theorem disjoint_twicePuncturedCommonWeightSpace_half_radial_zero (n : ℕ) :
    Disjoint (twicePuncturedCommonWeightSpace n (n / 2))
      (Submodule.map (twicePuncturedRadialSubspace n).subtype
        (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) 0)) :=
  (disjoint_iSup_twicePuncturedCommon_radial n).mono
    (le_iSup (twicePuncturedCommonWeightSpace n) (n / 2)) (Submodule.map_subtype_le _ _)
/-- **Even-$n$ zero-eigenvalue multiplicity for $\hat{\hat{Q}}_n$**: for `1 ≤ n` and `Even n`,
`0` has multiplicity $\left(\binom{n}{n/2} - 1\right) + 1 = \binom{n}{n/2}$ in
`twicePuncturedHypercubeGraph n`. -/
theorem eigenvalueMultiplicity_twicePuncturedHypercubeGraph_zero_of_even {n : ℕ} (hn : 1 ≤ n)
    (heven : Even n) :
    (twicePuncturedHypercubeGraph n).eigenvalueMultiplicity 0 = n.choose (n / 2) := by
  have h0_mem := (zero_mem_roots_twicePuncturedKacCharpoly_iff hn).mpr heven
  have hle : n / 2 ≤ n := Nat.div_le_self n 2
  have hpos : 0 < n.choose (n / 2) := Nat.choose_pos hle
  rw [← finrank_eigenspace_eq_eigenvalueMultiplicity,
    ← (twicePuncturedEigenspaceEquiv n 0).finrank_eq,
    eigenspace_twicePuncturedHypercubeAdjEnd_zero_of_even heven]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (twicePuncturedCommonWeightSpace n (n / 2))
    (Submodule.map (twicePuncturedRadialSubspace n).subtype
      (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) 0))
  rw [(disjoint_twicePuncturedCommonWeightSpace_half_radial_zero n).eq_bot, finrank_bot, add_zero,
    finrank_twicePuncturedCommonWeightSpace hle,
    finrank_map_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots h0_mem] at hsum
  omega
/-- When `n` is odd, `0` has multiplicity `0` in `twicePuncturedHypercubeGraph n`. -/
theorem eigenvalueMultiplicity_twicePuncturedHypercubeGraph_zero_of_odd {n : ℕ} (hodd : Odd n) :
    (twicePuncturedHypercubeGraph n).eigenvalueMultiplicity 0 = 0 := by
  by_contra hne
  have hmem := (mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _ 0).mpr
    (Nat.pos_of_ne_zero hne)
  rw [mem_spectrumMultiset_twicePuncturedHypercubeGraph_iff] at hmem
  rcases hmem with ⟨k, _, hk0⟩ | hM0
  · have h2k : 2 * k = n := Nat.cast_injective (by push_cast; linarith : ((2 * k : ℕ) : ℝ) = n)
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨k, by omega⟩
  · have hn1 : 1 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
    exact (Nat.not_even_iff_odd.mpr hodd)
      ((zero_mem_roots_twicePuncturedKacCharpoly_iff hn1).mp hM0)
/-- Whenever `k ≤ n` and `2 * k ≠ n`, the $(n - 2k)$-eigenspace of
`twicePuncturedHypercubeAdjEnd n` equals `twicePuncturedCommonWeightSpace n k`. -/
theorem eigenspace_twicePuncturedHypercubeAdjEnd_sub_two_mul_of_ne {n k : ℕ} (hk : k ≤ n)
    (hne : 2 * k ≠ n) :
    Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ)) =
      twicePuncturedCommonWeightSpace n k := by
  rw [eigenspace_twicePuncturedHypercubeAdjEnd_sub_two_mul]
  have hne0 : (n : ℝ) - 2 * (k : ℝ) ≠ 0 := fun h0 ↦ hne
    (Nat.cast_injective (by push_cast; linarith : ((2 * k : ℕ) : ℝ) = n))
  have hkac := mem_roots_kacCharpoly_iff.mpr ⟨k, hk, rfl⟩
  have hnotM : (n : ℝ) - 2 * (k : ℝ) ∉ (twicePuncturedKacCharpoly n).roots := fun hM ↦
    notMem_roots_kacCharpoly_of_mem_roots_twicePunctured_of_ne_zero hM hne0 hkac
  rw [eigenspace_eq_bot_of_notMem_roots_charpoly (by rwa [charpoly_twicePuncturedRadialAdjEnd]),
    Submodule.map_bot, sup_bot_eq]
/-- Whenever `k ≤ n` and `2 * k ≠ n`, the multiplicity of $n - 2k$ in
`twicePuncturedHypercubeGraph n` ($\hat{\hat{Q}}_n$) equals $\binom{n}{k} - 1$. -/
theorem eigenvalueMultiplicity_twicePuncturedHypercubeGraph_sub_two_mul_of_ne {n k : ℕ}
    (hk : k ≤ n) (hne : 2 * k ≠ n) :
    (twicePuncturedHypercubeGraph n).eigenvalueMultiplicity ((n : ℝ) - 2 * (k : ℝ)) =
      n.choose k - 1 := by
  rw [← finrank_eigenspace_eq_eigenvalueMultiplicity,
    ← (twicePuncturedEigenspaceEquiv n _).finrank_eq,
    eigenspace_twicePuncturedHypercubeAdjEnd_sub_two_mul_of_ne hk hne,
    finrank_twicePuncturedCommonWeightSpace hk]
/-- For every nonzero root `μ ≠ 0` of $M(X)$, the `μ`-eigenspace of `twicePuncturedHypercubeAdjEnd`
coincides with the $1$-dimensional radial `μ`-eigenspace. -/
theorem eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_roots_of_ne_zero {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (twicePuncturedKacCharpoly n).roots) (hμ0 : μ ≠ 0) :
    Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) μ =
      Submodule.map (twicePuncturedRadialSubspace n).subtype
        (Module.End.eigenspace (twicePuncturedRadialAdjEnd n) μ) := by
  have hnotK := notMem_roots_kacCharpoly_of_mem_roots_twicePunctured_of_ne_zero hμ hμ0
  have hbot : (⨆ (k ∈ Finset.Ico 1 n) (_ : (n : ℝ) - 2 * (k : ℝ) = μ),
      twicePuncturedCommonWeightSpace n k) = ⊥ :=
    le_antisymm (iSup₂_le fun k hk ↦ iSup_le fun heq ↦ (hnotK (mem_roots_kacCharpoly_iff.mpr
      ⟨k, (Finset.mem_Ico.mp hk).2.le, heq.symm⟩)).elim) bot_le
  rw [eigenspace_twicePuncturedHypercubeAdjEnd, hbot, bot_sup_eq]
/-- Every nonzero root `μ` of $M(X)$ has multiplicity `1` in `twicePuncturedHypercubeGraph n`. -/
theorem eigenvalueMultiplicity_twicePuncturedHypercubeGraph_of_mem_roots_of_ne_zero {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (twicePuncturedKacCharpoly n).roots) (hμ0 : μ ≠ 0) :
    (twicePuncturedHypercubeGraph n).eigenvalueMultiplicity μ = 1 := by
  rw [← finrank_eigenspace_eq_eigenvalueMultiplicity,
    ← (twicePuncturedEigenspaceEquiv n μ).finrank_eq,
    eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_roots_of_ne_zero hμ hμ0,
    finrank_map_eigenspace_twicePuncturedRadialAdjEnd_of_mem_roots hμ]
/-- For every nonzero root `μ` of $M(X)$, the `μ`-eigenspace in $\hat{\hat{V}}$ is $S_n$-fixed. -/
theorem permTwicePuncturedCubeSpaceLin_eq_self_of_mem_eigenspace_of_ne_zero {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (twicePuncturedKacCharpoly n).roots) (hμ0 : μ ≠ 0)
    {v : twicePuncturedCubeSpace n}
    (hv : v ∈ Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) μ)
    (σ : Equiv.Perm (Fin n)) : permTwicePuncturedCubeSpaceLin σ v = v := by
  rw [eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_roots_of_ne_zero hμ hμ0] at hv
  exact permTwicePuncturedCubeSpaceLin_eq_self_of_mem_map_eigenspace hv σ
end FullEigenspacesAndCharpolys

/-! ### 2. Concrete Intended-Domain Benchmark: Rhombic Dodecahedron $\hat{\hat{Q}}_4$ -/

section RhombicDodecahedronBenchmark
private lemma twicePuncturedKacCharpoly_four_aux :
    twicePuncturedKacCharpoly 4 = X ^ 3 - C 12 * X := by
  rw [twicePuncturedKacCharpoly_def, Matrix.interiorKacSubmatrix_eq_tridiagonalMatrix]
  change (Matrix.tridiagonalMatrix (fun j ↦ ((j + 2 : ℕ) : ℝ)) (fun _ ↦ 0)
      (fun i ↦ ((4 - (i + 1) : ℕ) : ℝ)) 3).charpoly = X ^ 3 - C 12 * X
  rw [Matrix.charpoly_tridiagonalMatrix_add_two, Matrix.charpoly_tridiagonalMatrix_add_two,
    Matrix.charpoly_tridiagonalMatrix_one, Matrix.charpoly_tridiagonalMatrix_zero]
  norm_num [C_ofNat]; ring
/-- Spectrum benchmark for the $14$-vertex rhombic dodecahedron `twicePuncturedHypercubeGraph 4`:
`0` has multiplicity `6`, `±2` have `3`, and `±2√3` have `1`. -/
theorem rhombicDodecahedron_spectrum_witness :
    Fintype.card (TwicePuncturedZModCube 4) = 14 ∧
      (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity 0 = 6 ∧
      (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity 2 = 3 ∧
      (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity (-2) = 3 ∧
      (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity (2 * Real.sqrt 3) = 1 ∧
      (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity (-(2 * Real.sqrt 3)) = 1 := by
  have h2 : (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity 2 = 3 := by
    have h41 := eigenvalueMultiplicity_twicePuncturedHypercubeGraph_sub_two_mul_of_ne
      (n := 4) (k := 1) (by decide) (by decide); norm_num at h41; exact h41
  have hn2 : (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity (-2) = 3 := by
    have h43 := eigenvalueMultiplicity_twicePuncturedHypercubeGraph_sub_two_mul_of_ne
      (n := 4) (k := 3) (by decide) (by decide); norm_num at h43; exact h43
  have hsqrt_pos : 0 < 2 * Real.sqrt 3 := by positivity
  have hsqrt_mem : 2 * Real.sqrt 3 ∈ (twicePuncturedKacCharpoly 4).roots := by
    rw [Polynomial.mem_roots (monic_twicePuncturedKacCharpoly 4).ne_zero,
      Polynomial.IsRoot.def, twicePuncturedKacCharpoly_four_aux]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    rw [show (2 * Real.sqrt 3) ^ 3 - 12 * (2 * Real.sqrt 3) =
        (8 * (Real.sqrt 3) ^ 2 - 24) * Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  have hnsqrt := (neg_mem_roots_twicePuncturedKacCharpoly_iff 4 _).mpr hsqrt_mem
  have h0 : (twicePuncturedHypercubeGraph 4).eigenvalueMultiplicity 0 = 6 := by
    rw [eigenvalueMultiplicity_twicePuncturedHypercubeGraph_zero_of_even (by decide) ⟨2, rfl⟩]
    decide
  exact ⟨by rw [card_twicePuncturedZModCube (by decide)]; decide, h0, h2, hn2,
    eigenvalueMultiplicity_twicePuncturedHypercubeGraph_of_mem_roots_of_ne_zero hsqrt_mem
      hsqrt_pos.ne',
    eigenvalueMultiplicity_twicePuncturedHypercubeGraph_of_mem_roots_of_ne_zero hnsqrt
      (neg_ne_zero.mpr hsqrt_pos.ne')⟩
end RhombicDodecahedronBenchmark
end Papers.arxiv_2608_27887
