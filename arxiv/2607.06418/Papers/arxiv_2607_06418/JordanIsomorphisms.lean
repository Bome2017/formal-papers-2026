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

public import Papers.arxiv_2607_06418.CornerTransport
public import Papers.arxiv_2607_06418.MatrixReductions

import Mathlib.Tactic.NoncommRing

/-!
# Jordan Isomorphisms of Algebras of Upper Triangular Matrices (`arXiv:2607.06418`, §4)

Formalizes Section 4 of `arXiv:2607.06418`, establishing the structural classification of
$\Phi$-linear Jordan isomorphisms $\varphi : T(R) \to T(S)$ between algebras of $n \times n$
upper-triangular matrices ($n \ge 3$) over unital associative $\Phi$-algebras $R$ and $S$:
every Jordan isomorphism decomposes along a central idempotent $h \in \Phi$ into a corner
isomorphism $\psi_1 : hR \simeqₐ[\Phi] hS$ and a corner anti-isomorphism
$\psi_2 : (1 - h)R \simeqₐ[\Phi] ((1 - h)S)^{\mathrm{op}}$ up to conjugation by
$g_1 \in UT(n, S)$ and $g_2 \in \mathrm{Diag}(S^\times)$.

## Main declarations

- `Papers.arxiv_2607_06418.lemma4_idempotent_diag`: Lemma 4, proving that $\varphi(e_{11}(1_R))$
  has diagonal $(h, 0, \dots, 0, 1 - h)$ for an idempotent $h \in \Phi$.
- `Papers.arxiv_2607_06418.lemma5_corner_iso`: Lemma 5, representing $\varphi|_{hT(R)}$ as
  $\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}$ for a corner isomorphism $\psi : hR \to hS$.
- `Papers.arxiv_2607_06418.lemma6_corner_antiIso`: Lemma 6, representing $\varphi|_{fT(R)}$ as
  $\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}$ for a corner anti-isomorphism
  $\psi : fR \to (fS)^{\mathrm{op}}$.
- `Papers.arxiv_2607_06418.theorem2_jordan_isomorphism`: Theorem 2, the complete decomposition
  $\varphi = \widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 + \widetilde{\psi}_2)$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Theorem 2 (lines 275–293) and Section 4 (Lemmas 4–6 and Theorem 2,
lines 1517–2079).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

section JordanIsomorphisms

private abbrev CornerUT (Φ : Type*) [CommRing Φ] (n : ℕ) (S : Type*) [Ring S] [Algebra Φ S]
    (h : Φ) (hh : IsIdempotentElem h) :=
  upperTriangularAlg Φ n (IdempotentCorner Φ S h hh)

variable {Φ : Type*} [CommRing Φ] {n : ℕ}

private abbrev matEntry {R : Type*} [Ring R] [Algebra Φ R]
    (M : upperTriangularAlg Φ n R) (i j : Fin n) : R :=
  (M : Matrix (Fin n) (Fin n) R) i j

private lemma matEntry_add {R : Type*} [Ring R] [Algebra Φ R]
    (A B : upperTriangularAlg Φ n R) (r s : Fin n) :
    matEntry (A + B) r s = matEntry A r s + matEntry B r s := rfl

private lemma matEntry_sub {R : Type*} [Ring R] [Algebra Φ R]
    (A B : upperTriangularAlg Φ n R) (r s : Fin n) :
    matEntry (A - B) r s = matEntry A r s - matEntry B r s := rfl

private lemma matEntry_smul {R : Type*} [Ring R] [Algebra Φ R]
    (c : Φ) (A : upperTriangularAlg Φ n R) (r s : Fin n) :
    matEntry (c • A) r s = c • matEntry A r s := rfl

private lemma matEntry_zero {R : Type*} [Ring R] [Algebra Φ R] (r s : Fin n) :
    matEntry (0 : upperTriangularAlg Φ n R) r s = 0 := rfl

private lemma matEntry_mul {R : Type*} [Ring R] [Algebra Φ R]
    (A B : upperTriangularAlg Φ n R) (r s : Fin n) :
    matEntry (A * B) r s = ∑ k : Fin n, matEntry A r k * matEntry B k s := rfl

/-! ### Ideal $\mathfrak{A}(R)$, Filtration $\mathfrak{A}(R)^m$, and Top-Right Corner $e_{1n}(R)$ -/

private lemma IsJordanHom.map_finset_sum {A B ι : Type*} [Ring A] [Algebra Φ A]
    [Ring B] [Algebra Φ B] {φ : A → B} (hφ : IsJordanHom Φ φ) (F : Finset ι) (f : ι → A) :
    φ (∑ x ∈ F, f x) = ∑ x ∈ F, φ (f x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hφ.map_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hφ.map_add, ih]

private lemma matEntry_sum {R ι : Type*} [Ring R] [Algebra Φ R]
    (F : Finset ι) (f : ι → upperTriangularAlg Φ n R) (r s : Fin n) :
    matEntry (∑ x ∈ F, f x) r s = ∑ x ∈ F, matEntry (f x) r s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [matEntry_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matEntry_add, ih]

private lemma eq_sum_diag_add_strict_choose {R : Type*} [Ring R] [Algebra Φ R]
    (M : upperTriangularAlg Φ n R) :
    M = (∑ i : Fin n, diagUnit i (Classical.choose (diag_mem_range M i))) +
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
        strictUnit p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 (matEntry M p.1.1 p.1.2) := by
  ext r s
  change matEntry M r s = matEntry ((∑ i : Fin n, diagUnit i _) + ∑ p ∈ _, _) r s
  rw [matEntry_add, matEntry_sum, matEntry_sum]
  simp only [matEntry, coe_diagUnit, coe_strictUnit, Matrix.single_apply]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [Finset.sum_eq_zero fun i _ ↦ by
          split_ifs with h1
          · exact absurd (h1.1.symm.trans h1.2) hrs.ne
          · rfl,
        zero_add, Finset.sum_eq_single ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩⟩]
    · simp
    · intro p _ hp
      have hp' : p.1 ≠ (r, s) := fun h ↦ hp (Subtype.ext h)
      simp only [ne_eq, Prod.ext_iff, not_and] at hp'
      split_ifs with h1
      · exact absurd h1.2 (hp' h1.1)
      · rfl
    · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
  · rw [Finset.sum_eq_single r, Finset.sum_eq_zero fun p _ ↦ ?_, add_zero]
    · simp [Classical.choose_spec (diag_mem_range M r)]
    · have hlt := (Finset.mem_filter.mp p.2).2
      split_ifs with h1
      · exact absurd (h1.1.trans h1.2.symm) hlt.ne
      · rfl
    · intro i _ hir; simp [hir]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1
        · exact absurd (h1.1.symm.trans h1.2) hsr.ne'
        · rfl,
      Finset.sum_eq_zero fun p _ ↦ ?_, add_zero, isUpperTriangular_of_mem M hsr]
    have hlt := (Finset.mem_filter.mp p.2).2
    split_ifs with h1
    · rw [h1.1, h1.2] at hlt
      exact absurd hlt (lt_asymm hsr)
    · rfl

private def jordanAssoc {A : Type*} [Ring A] (a b c : A) : A :=
  ((a * b + b * a) * c + c * (a * b + b * a)) -
    ((a * c + c * a) * b + b * (a * c + c * a))

private lemma jordanAssoc_mem_strictUpperIdeal {R : Type*} [Ring R] [Algebra Φ R]
    (a b c : upperTriangularAlg Φ n R) :
    jordanAssoc a b c ∈ strictUpperIdeal Φ n R := by
  intro i
  have hut (M : upperTriangularAlg Φ n R) : (M : Matrix (Fin n) (Fin n) R).IsUpperTriangular :=
    isUpperTriangular_of_mem M
  have hdiag_mul (X Y : upperTriangularAlg Φ n R) :
      matEntry (X * Y) i i = matEntry X i i * matEntry Y i i :=
    Matrix.mul_apply_diag_of_isUpperTriangular (hut X) (hut Y) i
  simp only [jordanAssoc, matEntry_sub, matEntry_add, hdiag_mul, matEntry]
  rcases diag_mem_range a i with ⟨α, hα⟩
  rcases diag_mem_range b i with ⟨β, hβ⟩
  rcases diag_mem_range c i with ⟨γ, hγ⟩
  simp only [← hα, ← hβ, ← hγ, ← map_mul, ← map_add, ← map_sub]
  rw [← map_zero (algebraMap Φ R)]
  congr 1; ring

private lemma strictUnit_eq_jordanAssoc {R : Type*} [Ring R] [Algebra Φ R]
    (i j : Fin n) (hij : i < j) (r : R) :
    strictUnit (Φ := Φ) i j hij r =
      jordanAssoc (diagUnit i 1) (strictUnit i j hij r) (diagUnit j 1) := by
  have h1 : (diagUnit (Φ := Φ) (R := R) i 1) * strictUnit i j hij r +
      strictUnit i j hij r * diagUnit i 1 = strictUnit i j hij r := by
    rw [diagUnit_mul_strictUnit, strictUnit_mul_diagUnit]; simp [hij.ne', one_smul]
  have h2 : strictUnit (Φ := Φ) i j hij r * diagUnit j 1 +
      diagUnit j 1 * strictUnit i j hij r = strictUnit i j hij r := by
    rw [strictUnit_mul_diagUnit, diagUnit_mul_strictUnit]; simp [hij.ne', one_smul]
  have h3 : (diagUnit (Φ := Φ) (R := R) i 1) * diagUnit j 1 +
      diagUnit j 1 * diagUnit i 1 = 0 := by
    rw [diagUnit_mul_diagUnit, diagUnit_mul_diagUnit]; simp [hij.ne, hij.ne']
  simp only [jordanAssoc, h1, h2, h3, zero_mul, mul_zero, add_zero, sub_zero]

private lemma sum_strictUnits_of_mem_strictUpperIdeal {R : Type*} [Ring R] [Algebra Φ R]
    {M : upperTriangularAlg Φ n R} (hM : M ∈ strictUpperIdeal Φ n R) :
    M = ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).attach,
      strictUnit p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 (matEntry M p.1.1 p.1.2) := by
  have h0 : (∑ i : Fin n, diagUnit (Φ := Φ) (R := R) i
      (Classical.choose (diag_mem_range M i))) = 0 := by
    ext r s
    change matEntry (∑ i : Fin n, diagUnit i _) r s = matEntry 0 r s
    rw [matEntry_sum, matEntry_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [matEntry, coe_diagUnit, Matrix.single_apply]
    split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩
      rw [Classical.choose_spec (diag_mem_range M i), hM i]
    · rfl
  conv_lhs => rw [eq_sum_diag_add_strict_choose M, h0, zero_add]

private lemma map_mem_strictUpperIdeal {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {φ : upperTriangularAlg Φ n R → upperTriangularAlg Φ n S}
    (hφ : IsJordanHom Φ φ) {M : upperTriangularAlg Φ n R}
    (hM : M ∈ strictUpperIdeal Φ n R) :
    φ M ∈ strictUpperIdeal Φ n S := by
  rw [sum_strictUnits_of_mem_strictUpperIdeal hM, hφ.map_finset_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [strictUnit_eq_jordanAssoc]
  simp only [jordanAssoc, hφ.map_sub, hφ.map_antiComm]
  exact jordanAssoc_mem_strictUpperIdeal _ _ _

private theorem mem_strictUpperIdeal_iff_map {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    (M : upperTriangularAlg Φ n R) :
    M ∈ strictUpperIdeal Φ n R ↔ φ M ∈ strictUpperIdeal Φ n S :=
  ⟨map_mem_strictUpperIdeal hφ, fun h ↦ by simpa using map_mem_strictUpperIdeal hφ_symm h⟩

private lemma exists_preimage_strictUnit_top {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] (hn : 3 ≤ n)
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm) (s : S) :
    ∃ r : R, φ (strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      (Fin.lt_def.mpr (by simp; omega)) r) =
      strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega)) s := by
  have h0n : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by simp; omega)
  let b := strictUnit (Φ := Φ) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n s
  have hb_mem : b ∈ strictUpperIdeal Φ n S := fun i ↦ by
    simp only [b, coe_strictUnit, Matrix.single_apply]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.trans h.2.symm) h0n.ne)
  have ha_mem : φ.symm b ∈ strictUpperIdeal Φ n R := by
    rw [mem_strictUpperIdeal_iff_map φ hφ hφ_symm]; simpa using hb_mem
  have ha_ann : ∀ x ∈ strictUpperIdeal Φ n R, φ.symm b * x + x * φ.symm b = 0 := by
    intro x hx
    have hy_mem : φ x ∈ strictUpperIdeal Φ n S :=
      (mem_strictUpperIdeal_iff_map φ hφ hφ_symm x).mp hx
    have hb_pow : b ∈ strictUpperPow Φ n S (n - 1) :=
      strictUnit_mem_strictUpperPow ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n (by simp) s
    have hy_pow : φ x ∈ strictUpperPow Φ n S 1 := by rwa [strictUpperPow_one]
    have hby := eq_zero_of_mem_strictUpperPow_of_le (by omega : n ≤ (n - 1) + 1)
      (mul_mem_strictUpperPow (k := n - 1) (m := 1) hb_pow hy_pow)
    have hyb := eq_zero_of_mem_strictUpperPow_of_le (by omega : n ≤ 1 + (n - 1))
      (mul_mem_strictUpperPow (k := 1) (m := n - 1) hy_pow hb_pow)
    have hanti := hφ_symm.map_antiComm b (φ x)
    rw [hby, hyb, add_zero, hφ_symm.map_zero, Equiv.symm_apply_apply] at hanti
    exact hanti.symm
  refine ⟨matEntry (φ.symm b) ⟨0, by omega⟩ ⟨n - 1, by omega⟩, ?_⟩
  suffices h : φ.symm b = strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n
      (matEntry (φ.symm b) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) by
    have hφh := congrArg φ h
    rw [Equiv.apply_symm_apply] at hφh
    exact hφh.symm
  ext i j
  rw [coe_strictUnit, Matrix.single_apply]
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩; rfl
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · by_cases hi0 : 0 < i.1
      · have h0i : (⟨0, by omega⟩ : Fin n) < i := Fin.lt_def.mpr (by simpa using hi0)
        let x := strictUnit (Φ := Φ) ⟨0, by omega⟩ i h0i (1 : R)
        have hx : x ∈ strictUpperIdeal Φ n R := fun k ↦ by
          simp only [x, coe_strictUnit, Matrix.single_apply]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.trans h.2.symm) h0i.ne)
        have h0 := congrFun (congrFun (congrArg Subtype.val (ha_ann x hx)) ⟨0, by omega⟩) j
        simp only [Subalgebra.coe_add, Matrix.add_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply, x] at h0
        simp only [hlt.ne', ↓reduceIte, zero_add, one_mul] at h0
        exact h0
      · have hi_eq : (⟨0, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
        have hj_lt : j.1 < n - 1 :=
          lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2)
            (fun hge ↦ hij ⟨hi_eq, Fin.ext (by simp; omega)⟩)
        have hjn : j < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by simpa using hj_lt)
        let x := strictUnit (Φ := Φ) j ⟨n - 1, by omega⟩ hjn (1 : R)
        have hx : x ∈ strictUpperIdeal Φ n R := fun k ↦ by
          simp only [x, coe_strictUnit, Matrix.single_apply]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.trans h.2.symm) hjn.ne)
        have h0 := congrFun (congrFun (congrArg Subtype.val (ha_ann x hx)) i) ⟨n - 1, by omega⟩
        simp only [Subalgebra.coe_add, Matrix.add_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply, x] at h0
        simp only [hlt.ne, ↓reduceIte, add_zero, mul_one] at h0
        exact h0
    · exact ha_mem i
    · exact isUpperTriangular_of_mem (φ.symm b) hgt

private lemma map_mem_strictUpperPow {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {φ : upperTriangularAlg Φ n R → upperTriangularAlg Φ n S}
    (hφ : IsJordanHom Φ φ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {M : upperTriangularAlg Φ n R},
      M ∈ strictUpperPow Φ n R m → φ M ∈ strictUpperPow Φ n S m
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, M, hM => by rw [strictUpperPow_one] at hM ⊢; exact map_mem_strictUpperIdeal hφ hM
  | m + 2, _, M, hM => by
    have hM_ideal : M ∈ strictUpperIdeal Φ n R := by
      rw [← strictUpperPow_one]; exact fun i j hij ↦ hM i j (by omega)
    rw [sum_strictUnits_of_mem_strictUpperIdeal hM_ideal, hφ.map_finset_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    by_cases hdist : a.1.1 + (m + 2) ≤ a.1.2
    · let k : Fin n := ⟨a.1.1 + (m + 1), by omega⟩
      have hik : a.1.1 < k := Fin.lt_def.mpr (by simp [k])
      have hkj : k < a.1.2 := Fin.lt_def.mpr (by simp [k]; omega)
      have hdecomp :
          strictUnit (Φ := Φ) a.1.1 a.1.2 (Finset.mem_filter.mp a.2).2
            (matEntry M a.1.1 a.1.2) =
          strictUnit a.1.1 k hik (matEntry M a.1.1 a.1.2) * strictUnit k a.1.2 hkj 1 +
          strictUnit k a.1.2 hkj 1 * strictUnit a.1.1 k hik (matEntry M a.1.1 a.1.2) := by
        rw [strictUnit_mul_strictUnit, strictUnit_mul_strictUnit]
        simp only [↓reduceDIte, (Finset.mem_filter.mp a.2).2.ne', mul_one, add_zero]
      rw [hdecomp, hφ.map_antiComm]
      have h1 := map_mem_strictUpperPow hφ (m + 1) (by omega)
        (strictUnit_mem_strictUpperPow a.1.1 k hik (by simp [k]) (matEntry M a.1.1 a.1.2))
      have h2 := map_mem_strictUpperPow hφ 1 le_rfl
        (strictUnit_mem_strictUpperPow k a.1.2 hkj (by omega) (1 : R))
      refine Submodule.add_mem _ (mul_mem_strictUpperPow (k := m + 1) (m := 1) h1 h2) ?_
      have h21 := mul_mem_strictUpperPow (k := 1) (m := m + 1) h2 h1
      rwa [show 1 + (m + 1) = m + 2 by omega] at h21
    · have h0 : matEntry M a.1.1 a.1.2 = 0 := hM a.1.1 a.1.2 (by omega)
      rw [h0, strictUnit_zero, hφ.map_zero]; exact zero_mem _

private theorem mem_strictUpperPow_iff_map {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    {m : ℕ} (hm : 1 ≤ m) (M : upperTriangularAlg Φ n R) :
    M ∈ strictUpperPow Φ n R m ↔ φ M ∈ strictUpperPow Φ n S m :=
  ⟨map_mem_strictUpperPow hφ m hm, fun h ↦ by simpa using map_mem_strictUpperPow hφ_symm m hm h⟩

/-! ### Lemma 4: Diagonal Image of $e_{11}(1_R)$ -/

/-- Lemma 4: For $n \ge 3$ and a Jordan isomorphism $\varphi : T(R) \to T(S)$,
the diagonal of $\varphi(e_{11}(1_R))$ is $(h, 0, \dots, 0, 1 - h)$ for an idempotent
$h \in \Phi$. -/
theorem lemma4_idempotent_diag {n : ℕ} (hn : 3 ≤ n)
    {R : Type*} [Ring R] [Algebra Φ R]
    {S : Type*} [Ring S] [Algebra Φ S] [FaithfulSMul Φ S]
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm) :
    ∃ h : Φ, IsIdempotentElem h ∧
      diagScalar (φ (diagUnit ⟨0, by omega⟩ 1)) ⟨0, by omega⟩ = h ∧
      (∀ i : Fin n, 0 < i.1 → i.1 < n - 1 →
        diagScalar (φ (diagUnit ⟨0, by omega⟩ 1)) i = 0) ∧
      diagScalar (φ (diagUnit ⟨0, by omega⟩ 1)) ⟨n - 1, by omega⟩ = 1 - h := by
  let E := φ (diagUnit ⟨0, by omega⟩ (1 : Φ))
  let α : Fin n → Φ := diagScalar E
  have h0n : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by simp; omega)
  obtain ⟨r₀, htop_eq⟩ := exists_preimage_strictUnit_top hn φ hφ hφ_symm (1 : S)
  have hanti_pre :
      diagUnit (Φ := Φ) (R := R) ⟨0, by omega⟩ 1 *
        strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n r₀ +
      strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n r₀ *
        diagUnit ⟨0, by omega⟩ 1 =
      strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n r₀ := by
    rw [diagUnit_mul_strictUnit, strictUnit_mul_diagUnit]; simp [h0n.ne', one_smul]
  have hanti_post := hφ.map_antiComm (diagUnit ⟨0, by omega⟩ (1 : Φ))
    (strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n r₀)
  rw [hanti_pre, htop_eq] at hanti_post
  have hsum_end : α ⟨0, by omega⟩ + α ⟨n - 1, by omega⟩ = 1 := by
    have hentry := (antiComm_strictUnit_entry E ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      h0n (1 : S)).1
    rw [← hanti_post] at hentry
    simp only [coe_strictUnit, Matrix.single_apply, true_and, ↓reduceIte,
      Algebra.smul_def, mul_one, ← map_add (algebraMap Φ S)] at hentry
    rw [← map_one (algebraMap Φ S)] at hentry
    exact FaithfulSMul.algebraMap_injective Φ S hentry.symm
  have horth_diag : ∀ i j : Fin n, i < j → α i * α j = 0 := by
    intro i j hij
    let y := strictUnit (Φ := Φ) i j hij (1 : S)
    have hy : y ∈ strictUpperIdeal Φ n S := fun k ↦ by
      simp only [y, coe_strictUnit, Matrix.single_apply]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.trans h.2.symm) hij.ne)
    have hx : φ.symm y ∈ strictUpperIdeal Φ n R := by
      rw [mem_strictUpperIdeal_iff_map φ hφ hφ_symm]; simpa using hy
    have htriple_pre :
        diagUnit (Φ := Φ) (R := R) ⟨0, by omega⟩ 1 * φ.symm y *
          diagUnit ⟨0, by omega⟩ 1 = 0 := by
      ext r s; simp [hx ⟨0, by omega⟩]
    have htriple_post := hφ.map_triple (diagUnit ⟨0, by omega⟩ (1 : Φ)) (φ.symm y)
    rw [htriple_pre, hφ.map_zero, Equiv.apply_symm_apply] at htriple_post
    have hentry := (triple_strictUnit_entry E i j hij (1 : S)).1
    rw [← htriple_post] at hentry
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply,
      Algebra.smul_def, mul_one, ← map_zero (algebraMap Φ S)] at hentry
    exact FaithfulSMul.algebraMap_injective Φ S hentry.symm
  have hmid : ∀ i : Fin n, 0 < i.1 → i.1 < n - 1 → α i = 0 := by
    intro i hi0 hin
    have h1 := horth_diag ⟨0, by omega⟩ i (Fin.lt_def.mpr hi0)
    have h2 := horth_diag i ⟨n - 1, by omega⟩ (Fin.lt_def.mpr hin)
    calc
      α i = α i * 1 := (mul_one _).symm
      _ = α i * (α ⟨0, by omega⟩ + α ⟨n - 1, by omega⟩) := by rw [hsum_end]
      _ = α ⟨0, by omega⟩ * α i + α i * α ⟨n - 1, by omega⟩ := by ring
      _ = 0 := by rw [h1, h2, add_zero]
  have hlast : α ⟨n - 1, by omega⟩ = 1 - α ⟨0, by omega⟩ := eq_sub_of_add_eq' hsum_end
  have hidem : IsIdempotentElem (α ⟨0, by omega⟩) := by
    have h01 := horth_diag ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0n
    rw [hlast] at h01
    change α ⟨0, by omega⟩ * α ⟨0, by omega⟩ = α ⟨0, by omega⟩
    linear_combination -h01
  exact ⟨α ⟨0, by omega⟩, hidem, rfl, hmid, hlast⟩

/-! ### Corner Conjugations and Inductive Diagonalization $P(t)$ on $T(hR) \simeq T(hS)$ -/

private lemma cornerEmbed_mul {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h} (X Y : CornerUT Φ n S h hh) :
    cornerEmbed (hh := hh) (X * Y) = cornerEmbed (hh := hh) X * cornerEmbed (hh := hh) Y := by
  ext r s
  simp only [cornerEmbed_apply, Subalgebra.coe_mul, Matrix.mul_apply, IdempotentCorner.val_sum,
    IdempotentCorner.val_mul]

private lemma cornerEmbed_add {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h} (X Y : CornerUT Φ n S h hh) :
    cornerEmbed (hh := hh) (X + Y) = cornerEmbed (hh := hh) X + cornerEmbed (hh := hh) Y := by
  ext r s
  simp only [cornerEmbed_apply, Subalgebra.coe_add, Matrix.add_apply]
  rfl

private noncomputable def conjCornerOfAlgEquiv {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h}
    (e : upperTriangularAlg Φ n S ≃ₐ[Φ] upperTriangularAlg Φ n S)
    (he : ∀ X : CornerUT Φ n S h hh,
      cornerEmbed (hh := hh) (cornerProject (hh := hh) (e (cornerEmbed (hh := hh) X))) =
        e (cornerEmbed (hh := hh) X))
    (he_symm : ∀ Y : CornerUT Φ n S h hh,
      cornerEmbed (hh := hh) (cornerProject (hh := hh) (e.symm (cornerEmbed (hh := hh) Y))) =
        e.symm (cornerEmbed (hh := hh) Y)) :
    CornerUT Φ n S h hh ≃ₐ[Φ] CornerUT Φ n S h hh where
  toFun X := cornerProject (hh := hh) (e (cornerEmbed (hh := hh) X))
  invFun Y := cornerProject (hh := hh) (e.symm (cornerEmbed (hh := hh) Y))
  left_inv X := cornerEmbed_injective (by rw [he_symm, he, AlgEquiv.symm_apply_apply])
  right_inv Y := cornerEmbed_injective (by rw [he, he_symm, AlgEquiv.apply_symm_apply])
  map_mul' X Y := cornerEmbed_injective (by
    rw [he, cornerEmbed_mul, map_mul]
    conv_rhs => rw [cornerEmbed_mul, he X, he Y])
  map_add' X Y := cornerEmbed_injective (by
    rw [he, cornerEmbed_add, map_add]
    conv_rhs => rw [cornerEmbed_add, he X, he Y])
  commutes' c := cornerEmbed_injective (by
    rw [he]
    have harg : cornerEmbed (hh := hh) (algebraMap Φ (CornerUT Φ n S h hh) c) =
        algebraMap Φ (upperTriangularAlg Φ n S) (c * h) := by
      ext r s
      simp only [cornerEmbed_apply, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
        Matrix.smul_apply, OneMemClass.coe_one, Matrix.one_apply]
      by_cases hrs : r = s <;> simp [hrs, Algebra.smul_def, Algebra.commutes c]
    rw [harg, e.commutes (c * h)])

private lemma cornerEmbed_conjUnitriangular {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h}
    (g : TauCeti.upperUnitriangularGroup (Fin n) S) (X : CornerUT Φ n S h hh) :
    cornerEmbed (hh := hh)
        (cornerProject (hh := hh) (conjUnitriangular g (cornerEmbed (hh := hh) X))) =
      conjUnitriangular g (cornerEmbed (hh := hh) X) := by
  rw [cornerEmbed_cornerProject_eq_smul]
  ext i j
  rw [Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def, conjUnitriangular_apply,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := Algebra.commutes h (((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k)
  rw [← mul_assoc, ← mul_assoc, hc,
    mul_assoc (((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k),
    cornerEmbed_apply, (matEntry X k l).mul_val, mul_assoc]

private noncomputable def conjUTCorner {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h}
    (g : TauCeti.upperUnitriangularGroup (Fin n) S) :
    CornerUT Φ n S h hh ≃ₐ[Φ] CornerUT Φ n S h hh :=
  conjCornerOfAlgEquiv (conjUnitriangular g) (cornerEmbed_conjUnitriangular g)
    (fun Y ↦ by
      have hsymm : (conjUnitriangular (Φ := Φ) g).symm = conjUnitriangular g⁻¹ :=
        AlgEquiv.ext fun M ↦ (conjUnitriangular g).injective (by
          simp only [← AlgEquiv.trans_apply, ← conjUnitriangular_mul, mul_inv_cancel]
          ext i j; simp [conjUnitriangular_apply])
      rw [hsymm]; exact cornerEmbed_conjUnitriangular g⁻¹ Y)

private lemma cornerEmbed_conjUTCorner {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h}
    (g : TauCeti.upperUnitriangularGroup (Fin n) S) (X : CornerUT Φ n S h hh) :
    cornerEmbed (hh := hh) (conjUTCorner g X) =
      conjUnitriangular g (cornerEmbed (hh := hh) X) :=
  cornerEmbed_conjUnitriangular g X

private lemma conjUTCorner_mul {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h}
    (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S) (X : CornerUT Φ n S h hh) :
    conjUTCorner (hh := hh) (g₁ * g₂) X = conjUTCorner g₁ (conjUTCorner g₂ X) :=
  cornerEmbed_injective (by simp [cornerEmbed_conjUTCorner, conjUnitriangular_mul])

private lemma cornerEmbed_conjDiagUnits {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h} (d : Fin n → Sˣ) (X : CornerUT Φ n S h hh) :
    cornerEmbed (hh := hh)
        (cornerProject (hh := hh) (conjDiagUnits d (cornerEmbed (hh := hh) X))) =
      conjDiagUnits d (cornerEmbed (hh := hh) X) := by
  rw [cornerEmbed_cornerProject_eq_smul]
  ext i j
  rw [Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def, conjDiagUnits_apply,
    cornerEmbed_apply, ← mul_assoc, ← mul_assoc, Algebra.commutes h (d i : S),
    mul_assoc (d i : S), (matEntry X i j).mul_val]

private noncomputable def conjDiagCorner {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h} (d : Fin n → Sˣ) :
    CornerUT Φ n S h hh ≃ₐ[Φ] CornerUT Φ n S h hh :=
  conjCornerOfAlgEquiv (conjDiagUnits d) (cornerEmbed_conjDiagUnits d)
    (fun Y ↦ by
      have hsymm : (conjDiagUnits (Φ := Φ) d).symm = conjDiagUnits d⁻¹ :=
        AlgEquiv.ext fun M ↦ (conjDiagUnits d).injective (by
          simp only [← AlgEquiv.trans_apply, ← conjDiagUnits_mul, mul_inv_cancel]
          ext i j; simp [conjDiagUnits_apply])
      rw [hsymm]; exact cornerEmbed_conjDiagUnits d⁻¹ Y)

private lemma cornerEmbed_conjDiagCorner {S : Type*} [Ring S] [Algebra Φ S]
    {h : Φ} {hh : IsIdempotentElem h} (d : Fin n → Sˣ) (X : CornerUT Φ n S h hh) :
    cornerEmbed (hh := hh) (conjDiagCorner d X) =
      conjDiagUnits d (cornerEmbed (hh := hh) X) :=
  cornerEmbed_conjDiagUnits d X

private def DiagFixedUpTo {R S : Type*} [Ring R] [Algebra Φ R] [Ring S] [Algebra Φ S]
    (θ : upperTriangularAlg Φ n R → upperTriangularAlg Φ n S) (t : ℕ) : Prop :=
  ∀ i : Fin n, i.1 < t →
    (∀ r : Fin n, matEntry (θ (diagUnit i 1)) r r = if r = i then 1 else 0) ∧
    (∀ r s : Fin n, r.1 < t ∨ s.1 < t →
      matEntry (θ (diagUnit i 1)) r s = if r = i ∧ s = i then 1 else 0)

private lemma diagFixedUpTo_one {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {h : Φ} {hh : IsIdempotentElem h} (hn : 3 ≤ n)
    (θ : CornerUT Φ n R h hh ≃ CornerUT Φ n S h hh)
    (h0_diag : ∀ r : Fin n,
      matEntry (θ (diagUnit ⟨0, by omega⟩ 1)) r r = if r = ⟨0, by omega⟩ then 1 else 0) :
    ∃ g : TauCeti.upperUnitriangularGroup (Fin n) S,
      DiagFixedUpTo (fun X ↦ conjUTCorner (hh := hh) g (θ X)) 1 := by
  let k : Fin n := ⟨0, by omega⟩
  let Y := θ (diagUnit k 1)
  obtain ⟨g, hgrow, hgoff, _⟩ := exists_ut_clear_row (h := h) (cornerEmbed (hh := hh) Y) k
    (by rw [cornerEmbed_apply]; have h00 := h0_diag k; simp only [k, ↓reduceIte] at h00
        exact congrArg IdempotentCorner.val h00)
    (fun r hr ↦ by
      rw [cornerEmbed_apply]; have hrr := h0_diag r; simp only [k, hr, ↓reduceIte] at hrr
      exact congrArg IdempotentCorner.val hrr)
    (fun r s hr hs ↦ by
      have hs' : s.1 ≤ k.1 := hs
      have hs0 : s = k := Fin.ext (by simp [k] at hs' ⊢; omega)
      have hsr : s < r := Fin.lt_def.mpr (by
        rw [hs0]; have hne : r.1 ≠ k.1 := Fin.val_ne_of_ne hr; simp [k] at hne ⊢; omega)
      rw [cornerEmbed_apply, isUpperTriangular_of_mem Y hsr, IdempotentCorner.val_zero])
    (fun j _ ↦ (matEntry Y k j).mul_val)
  refine ⟨g, fun i hi ↦ ?_⟩
  have hik : i = k := Fin.ext (by simp [k]; omega)
  subst hik
  have hY' : ∀ r s : Fin n, matEntry (conjUTCorner (hh := hh) g Y) r s =
      if r = k then (if s = k then 1 else 0) else matEntry Y r s := by
    intro r s; apply IdempotentCorner.ext
    have hc := congrFun (congrFun (congrArg Subtype.val
      (cornerEmbed_conjUTCorner (hh := hh) g Y)) r) s
    rw [cornerEmbed_apply] at hc; rw [hc]
    split_ifs with hrk hsk
    · subst hrk; subst hsk; simpa using hgrow k
    · subst hrk; simpa [hsk] using hgrow s
    · exact hgoff r s hrk
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [hY' r r]; by_cases hrk : r = k <;> simp [hrk, Y, k, h0_diag r]
  · rw [hY' r s]; by_cases hrk : r = k
    · simp [hrk]
    · have hsk : s = k := Fin.ext (by
        rcases hrs with hr1 | hs1
        · exfalso; exact hrk (Fin.ext (by simp [k]; omega))
        · simp [k]; omega)
      have hkr : k < r := Fin.lt_def.mpr (by
        have hne : r.1 ≠ k.1 := Fin.val_ne_of_ne hrk; simp [k] at hne ⊢; omega)
      simp only [hrk, hsk, ↓reduceIte]
      exact isUpperTriangular_of_mem Y hkr

private lemma middle_diag_mul_entry {S : Type*} [Ring S] [Algebra Φ S]
    (A B Y : upperTriangularAlg Φ n S) {d : ℕ} (hd : d < n)
    (hA : A ∈ strictUpperPow Φ n S d) (hB : B ∈ strictUpperPow Φ n S (n - 1 - d)) :
    matEntry (A * Y * B) ⟨0, Nat.zero_lt_of_lt hd⟩
      ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos⟩ =
    matEntry A ⟨0, Nat.zero_lt_of_lt hd⟩ ⟨d, hd⟩ * matEntry Y ⟨d, hd⟩ ⟨d, hd⟩ *
      matEntry B ⟨d, hd⟩ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos⟩ := by
  let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hd⟩
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos⟩
  let k : Fin n := ⟨d, hd⟩
  rw [matEntry_mul, Finset.sum_eq_single k]
  · rw [matEntry_mul, Finset.sum_eq_single k]
    · intro m _ hmk
      rcases lt_or_gt_of_ne hmk with hltm | hgtm
      · have hm_lt : m.1 < i0.1 + d := by simp [i0, k] at hltm ⊢; omega
        have h0 : matEntry A i0 m = 0 := hA i0 m hm_lt
        rw [h0, zero_mul]
      · have h0 : matEntry Y m k = 0 := isUpperTriangular_of_mem Y hgtm
        rw [h0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro l _ hlk
    rcases lt_or_gt_of_ne hlk with hltl | hgtl
    · have hAY0 : matEntry (A * Y) i0 l = 0 := by
        rw [matEntry_mul]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hmd : m.1 < d
        · have hm_lt : m.1 < i0.1 + d := by simp [i0]; omega
          have h0 : matEntry A i0 m = 0 := hA i0 m hm_lt
          rw [h0, zero_mul]
        · have hltl' : l.1 < d := hltl
          have hlm : l < m := Fin.lt_def.mpr (by omega)
          have h0 : matEntry Y m l = 0 := isUpperTriangular_of_mem Y hlm
          rw [h0, mul_zero]
      rw [hAY0, zero_mul]
    · have hgtl' : d < l.1 := hgtl
      have hl_gt : ilast.1 < l.1 + (n - 1 - d) := by simp [ilast]; omega
      have h0 : matEntry B l ilast = 0 := hB l ilast hl_gt
      rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma diagFixedUpTo_step {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {h : Φ} {hh : IsIdempotentElem h} (hn : 3 ≤ n)
    {θ : CornerUT Φ n R h hh ≃ CornerUT Φ n S h hh}
    (hθ : IsJordanHom Φ θ) (hθ_symm : IsJordanHom Φ θ.symm)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < n) (hP : DiagFixedUpTo θ t) :
    ∃ g : TauCeti.upperUnitriangularGroup (Fin n) S,
      DiagFixedUpTo (fun X ↦ conjUTCorner (hh := hh) g (θ X)) (t + 1) := by
  let k : Fin n := ⟨t, ht⟩
  let Y := θ (diagUnit k 1)
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hk_idem : IsIdempotentElem (diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) k 1) := by
    change diagUnit k 1 * diagUnit k 1 = diagUnit k 1; rw [diagUnit_mul_diagUnit]; simp
  have hY_idem : IsIdempotentElem Y := by
    change Y * Y = Y; rw [← hθ.map_sq, hk_idem.eq]
  have hY_prev : ∀ r s : Fin n, r.1 < t ∨ s.1 < t → matEntry Y r s = 0 := by
    have hrow_prev : ∀ i : Fin n, i.1 < t → ∀ s : Fin n, matEntry Y i s = 0 := by
      intro i hit s
      have hik : i ≠ k := Fin.ne_of_val_ne (by simp [k]; omega)
      have hi_idem : IsIdempotentElem (diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) i 1) := by
        change diagUnit i 1 * diagUnit i 1 = diagUnit i 1; rw [diagUnit_mul_diagUnit]; simp
      have horth1 : diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) i 1 * diagUnit k 1 = 0 := by
        rw [diagUnit_mul_diagUnit]; simp [hik]
      have horth2 : diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) k 1 * diagUnit i 1 = 0 := by
        rw [diagUnit_mul_diagUnit]; simp [hik.symm]
      have hprod0 := (hθ.map_orthogonal_idempotents hi_idem hk_idem horth1 horth2).2.2.1
      have hentry := congrFun (congrFun (congrArg Subtype.val hprod0) i) s
      change matEntry (θ (diagUnit i 1) * Y) i s = matEntry 0 i s at hentry
      rw [matEntry_mul, matEntry_zero, Finset.sum_eq_single i] at hentry
      · have hii := (hP i hit).2 i i (Or.inl hit)
        simp only [↓reduceIte, and_self] at hii; rwa [hii, one_mul] at hentry
      · intro m _ hmi
        have him := (hP i hit).2 i m (Or.inl hit)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hmi)] at him; rw [him, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    intro r s hrs
    rcases hrs with hrt | hst
    · exact hrow_prev r hrt s
    · by_cases hrt : r.1 < t
      · exact hrow_prev r hrt s
      · have hlt_sr : s < r := Fin.lt_def.mpr (by omega)
        exact isUpperTriangular_of_mem Y hlt_sr
  have hY_gt : ∀ j : Fin n, t < j.1 → matEntry Y j j = 0 := by
    intro j htj
    let E0 := θ (diagUnit i0 1)
    have hi0j : i0 < j := Fin.lt_def.mpr (by simp [i0]; omega)
    let Z0 := strictUnit (Φ := Φ) i0 j hi0j (1 : IdempotentCorner Φ S h hh)
    let X0 := θ.symm Z0
    have hX0_pow : X0 ∈ strictUpperPow Φ n (IdempotentCorner Φ R h hh) j.1 := by
      rw [mem_strictUpperPow_iff_map θ hθ hθ_symm (by omega)]
      have hZ0 : Z0 ∈ strictUpperPow Φ n (IdempotentCorner Φ S h hh) j.1 :=
        strictUnit_mem_strictUpperPow i0 j hi0j (by simp [i0]) (1 : IdempotentCorner Φ S h hh)
      simpa [X0] using hZ0
    have hpre0 :
        (X0 * diagUnit i0 1 + diagUnit i0 1 * X0) * diagUnit k 1 +
          diagUnit k 1 * (X0 * diagUnit i0 1 + diagUnit i0 1 * X0) = 0 := by
      ext r s
      congr 1
      have hX0_r0 : ∀ r' : Fin n, matEntry X0 r' i0 = 0 :=
        fun r' ↦ hX0_pow r' i0 (by simp [i0]; omega)
      have hX0_0k : matEntry X0 i0 k = 0 := hX0_pow i0 k (by simp [i0, k]; omega)
      change matEntry _ r s = matEntry 0 r s
      simp only [matEntry_add, matEntry_zero, mul_diagUnit_apply, diagUnit_mul_apply,
        one_smul, hX0_r0]
      have h0k : i0 ≠ k := Fin.ne_of_val_ne (by simp [i0, k]; omega)
      by_cases hr0 : r = i0
      · subst hr0
        simp [h0k, hX0_0k]
      · simp [hr0, h0k.symm]
    have hpost0 := congrArg θ hpre0
    rw [hθ.map_zero, hθ.map_antiComm, hθ.map_antiComm, Equiv.apply_symm_apply] at hpost0
    have hentry := congrFun (congrFun (congrArg Subtype.val hpost0) i0) j
    change matEntry ((Z0 * E0 + E0 * Z0) * Y + Y * (Z0 * E0 + E0 * Z0)) i0 j =
      matEntry 0 i0 j at hentry
    rw [matEntry_add, matEntry_zero] at hentry
    have hright0 : matEntry (Y * (Z0 * E0 + E0 * Z0)) i0 j = 0 := by
      rw [matEntry_mul]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [hY_prev i0 m (Or.inl (by simp [i0]; omega)), zero_mul]
    have hZ0E0_Y : matEntry (Z0 * E0 * Y) i0 j = 0 := by
      rw [matEntry_mul]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases lt_trichotomy m j with hmj | hmj_eq | hjm
      · simp only [Z0, strictUnit_mul_apply, ↓reduceIte, one_mul]
        rw [isUpperTriangular_of_mem E0 hmj, zero_mul]
      · subst hmj_eq
        simp only [Z0, strictUnit_mul_apply, ↓reduceIte, one_mul]
        have hE0_mm := (hP i0 (by simp [i0]; omega)).1 m
        have hm0 : m ≠ i0 := Fin.ne_of_val_ne (by simp [i0]; omega)
        simp only [hm0, ↓reduceIte] at hE0_mm
        change matEntry (θ (diagUnit i0 1)) m m * matEntry Y m m = 0
        rw [hE0_mm, zero_mul]
      · have hYmj : matEntry Y m j = 0 := isUpperTriangular_of_mem Y hjm
        rw [hYmj, mul_zero]
    have hE0Z0_Y : matEntry (E0 * Z0 * Y) i0 j = matEntry Y j j := by
      rw [matEntry_mul, Finset.sum_eq_single j]
      · simp only [Z0, mul_strictUnit_apply, ↓reduceIte, mul_one]
        have hE0_00 := (hP i0 (by simp [i0]; omega)).1 i0
        simp only [↓reduceIte] at hE0_00
        change matEntry (θ (diagUnit i0 1)) i0 i0 * matEntry Y j j = matEntry Y j j
        rw [hE0_00, one_mul]
      · intro m _ hmj; simp [Z0, hmj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [add_mul, matEntry_add, hZ0E0_Y, hE0Z0_Y, zero_add, hright0, add_zero] at hentry
    exact hentry
  have hY_kk : matEntry Y k k = 1 := by
    obtain ⟨r₀, htop_eq⟩ := exists_preimage_strictUnit_top hn θ hθ hθ_symm
      (1 : IdempotentCorner Φ S h hh)
    have hY0 : ∀ m : Fin n, matEntry Y i0 m = 0 :=
      fun m ↦ hY_prev i0 m (Or.inl (by simp [i0]; omega))
    have hY_sq_kk : matEntry Y k k * matEntry Y k k = matEntry Y k k := by
      have hsq := congrFun (congrFun (congrArg Subtype.val hY_idem.eq) k) k
      rwa [Subalgebra.coe_mul,
        Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_of_mem Y)
          (isUpperTriangular_of_mem Y)] at hsq
    have hY_unit : IsUnit (matEntry Y k k) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ht) with hlast_t | hmid_t
      · have hkilast : k = ilast := Fin.ext (by simp [k, ilast, hlast_t])
        have hi0k : i0 < k := Fin.lt_def.mpr (by simp [i0, k]; omega)
        have htop_k : θ (strictUnit i0 k hi0k r₀) = strictUnit i0 k hi0k 1 := by
          simpa [hkilast] using htop_eq
        have hanti_pre :
            strictUnit (Φ := Φ) i0 k hi0k r₀ * diagUnit k 1 +
              diagUnit k 1 * strictUnit i0 k hi0k r₀ =
            strictUnit i0 k hi0k r₀ := by
          rw [strictUnit_mul_diagUnit, diagUnit_mul_strictUnit]
          simp [hi0k.ne', one_smul]
        have hanti_post := hθ.map_antiComm (strictUnit i0 k hi0k r₀) (diagUnit k 1)
        rw [hanti_pre, htop_k] at hanti_post
        have hentry := congrFun (congrFun (congrArg Subtype.val hanti_post) i0) k
        change matEntry (strictUnit i0 k hi0k 1) i0 k =
          matEntry (strictUnit i0 k hi0k 1 * Y + Y * strictUnit i0 k hi0k 1) i0 k at hentry
        rw [matEntry_add, matEntry_mul, matEntry_mul, Finset.sum_eq_single k] at hentry
        · have h0 : (∑ m : Fin n, matEntry Y i0 m *
              matEntry (strictUnit (Φ := Φ) i0 k hi0k 1) m k) = 0 :=
            Finset.sum_eq_zero fun m _ ↦ by rw [hY0 m, zero_mul]
          rw [h0, add_zero] at hentry
          simp only [matEntry, coe_strictUnit, Matrix.single_apply, true_and, ↓reduceIte,
            one_mul] at hentry
          change IsUnit ((Y : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k k)
          rw [← hentry]; exact isUnit_one
        · intro m _ hmk; simp [matEntry, coe_strictUnit, hmk.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hi0k : i0 < k := Fin.lt_def.mpr (by simp [i0, k]; omega)
        have hkilast : k < ilast := Fin.lt_def.mpr (by simp [k, ilast]; omega)
        let A1 := strictUnit (Φ := Φ) i0 k hi0k r₀
        let A2 := strictUnit (Φ := Φ) k ilast hkilast (1 : IdempotentCorner Φ R h hh)
        have hpre :
            (A1 * diagUnit k 1 + diagUnit k 1 * A1) * A2 +
              A2 * (A1 * diagUnit k 1 + diagUnit k 1 * A1) =
            strictUnit i0 ilast (hi0k.trans hkilast) r₀ := by
          have h1 : A1 * diagUnit k 1 + diagUnit k 1 * A1 = A1 := by
            dsimp only [A1]
            rw [strictUnit_mul_diagUnit, diagUnit_mul_strictUnit]; simp [hi0k.ne', one_smul]
          rw [h1]
          dsimp only [A1, A2]
          rw [strictUnit_mul_strictUnit, strictUnit_mul_strictUnit]
          simp only [↓reduceDIte, (hi0k.trans hkilast).ne', mul_one, add_zero]
        let B1 := θ A1; let B2 := θ A2
        have hB1_pow : B1 ∈ strictUpperPow Φ n (IdempotentCorner Φ S h hh) t :=
          (mem_strictUpperPow_iff_map θ hθ hθ_symm ht1 A1).mp
            (strictUnit_mem_strictUpperPow i0 k hi0k (by simp [i0, k]) r₀)
        have hB2_pow : B2 ∈ strictUpperPow Φ n (IdempotentCorner Φ S h hh) (n - 1 - t) :=
          (mem_strictUpperPow_iff_map θ hθ hθ_symm (by omega) A2).mp
            (strictUnit_mem_strictUpperPow k ilast hkilast (by simp [k, ilast]; omega) 1)
        have hpost := congrArg θ hpre
        rw [hθ.map_antiComm, hθ.map_antiComm, htop_eq] at hpost
        have hentry := congrFun (congrFun (congrArg Subtype.val hpost) i0) ilast
        change matEntry ((B1 * Y + Y * B1) * B2 + B2 * (B1 * Y + Y * B1)) i0 ilast =
          (Matrix.single i0 ilast (1 : IdempotentCorner Φ S h hh)) i0 ilast at hentry
        rw [Matrix.single_apply] at hentry
        simp only [true_and, ↓reduceIte] at hentry
        have ht2 : matEntry (Y * B1 * B2) i0 ilast = 0 := by
          rw [matEntry_mul]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [matEntry_mul, Finset.sum_eq_zero fun m _ ↦ by rw [hY0 m, zero_mul], zero_mul]
        have ht4 : matEntry (B2 * B1 * Y) i0 ilast = 0 := by
          have hB2B1 : B2 * B1 ∈ strictUpperPow Φ n (IdempotentCorner Φ S h hh) (n - 1) := by
            have hp := mul_mem_strictUpperPow hB2_pow hB1_pow
            rwa [show n - 1 - t + t = n - 1 by omega] at hp
          rw [matEntry_mul]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt l.2) with hltl | heql
          · have h0 : matEntry (B2 * B1) i0 l = 0 := hB2B1 i0 l (by simp [i0]; omega)
            rw [h0, zero_mul]
          · have hl_eq : l = ilast := Fin.ext (by simp [ilast, heql])
            subst hl_eq; rw [hY_gt ilast (by simp [ilast]; omega), mul_zero]
        have hB1_pow' :
            B1 ∈ strictUpperPow Φ n (IdempotentCorner Φ S h hh) (n - 1 - (n - 1 - t)) := by
          rwa [show n - 1 - (n - 1 - t) = t by omega]
        have hm1 : matEntry (B1 * Y * B2) i0 ilast =
            matEntry B1 i0 k * matEntry Y k k * matEntry B2 k ilast :=
          middle_diag_mul_entry B1 B2 Y ht hB1_pow hB2_pow
        have hm2 : matEntry (B2 * Y * B1) i0 ilast =
            matEntry B2 i0 ⟨n - 1 - t, by omega⟩ *
              matEntry Y ⟨n - 1 - t, by omega⟩ ⟨n - 1 - t, by omega⟩ *
              matEntry B1 ⟨n - 1 - t, by omega⟩ ilast :=
          middle_diag_mul_entry B2 B1 Y (by omega : n - 1 - t < n) hB2_pow hB1_pow'
        rw [add_mul, mul_add] at hentry
        simp only [matEntry_add, ← mul_assoc] at hentry
        rw [hm1, ht2, add_zero, hm2, ht4, zero_add] at hentry
        rcases diag_mem_range Y k with ⟨γ, hγ⟩
        have hcomm (x : IdempotentCorner Φ S h hh) : x * matEntry Y k k = matEntry Y k k * x := by
          change x * (Y : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k k =
            (Y : Matrix (Fin n) (Fin n) (IdempotentCorner Φ S h hh)) k k * x
          rw [← hγ]; exact (Algebra.commutes γ x).symm
        let k' : Fin n := ⟨n - 1 - t, by omega⟩
        by_cases hkk' : k' = k
        · rw [show (⟨n - 1 - t, by omega⟩ : Fin n) = k from hkk',
            hcomm (matEntry B1 i0 k), hcomm (matEntry B2 i0 k),
            mul_assoc, mul_assoc, ← mul_add] at hentry
          exact ⟨⟨matEntry Y k k, _, hentry, (hcomm _).trans hentry⟩, rfl⟩
        · have hYk'0 : matEntry Y k' k' = 0 := by
            have hne : k'.1 ≠ t := fun heq ↦ hkk' (Fin.ext (by simp [k, heq]))
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hY_prev k' k' (Or.inl hlt)
            · exact hY_gt k' hgt
          change _ + matEntry B2 i0 k' * matEntry Y k' k' * matEntry B1 k' ilast =
            (1 : IdempotentCorner Φ S h hh) at hentry
          rw [hYk'0, mul_zero, zero_mul, add_zero, hcomm (matEntry B1 i0 k), mul_assoc] at hentry
          exact ⟨⟨matEntry Y k k, _, hentry, (hcomm _).trans hentry⟩, rfl⟩
    rcases hY_unit with ⟨u, hu⟩
    have h1 := congrArg (· * (u⁻¹ : (IdempotentCorner Φ S h hh)ˣ).1) hY_sq_kk
    rw [← hu, mul_assoc, Units.mul_inv, mul_one] at h1; exact hu.symm.trans h1
  obtain ⟨g, hgrow, hgoff, hgcol⟩ := exists_ut_clear_row (h := h) (cornerEmbed (hh := hh) Y) k
    (by simp only [cornerEmbed_apply, hY_kk]; rfl)
    (fun r hr ↦ by
      have hne : r.1 ≠ t := fun h ↦ hr (Fin.ext (by simp [k, h]))
      by_cases hlt : r.1 < t
      · simp only [cornerEmbed_apply, hY_prev r r (Or.inl hlt), IdempotentCorner.val_zero]
      · simp only [cornerEmbed_apply, hY_gt r (by omega), IdempotentCorner.val_zero])
    (fun r s hr hs ↦ by
      have hne : r.1 ≠ t := fun h ↦ hr (Fin.ext (by simp [k, h]))
      have hs_le : s.1 ≤ t := Fin.le_def.mp hs
      by_cases hlt : r.1 < t
      · simp only [cornerEmbed_apply, hY_prev r s (Or.inl hlt), IdempotentCorner.val_zero]
      · have hsr : s < r := Fin.lt_def.mpr (by omega)
        simp only [cornerEmbed_apply, isUpperTriangular_of_mem Y hsr, IdempotentCorner.val_zero])
    (fun j _ ↦ (matEntry Y k j).mul_val)
  let θ' := θ.trans (conjUTCorner (hh := hh) g).toEquiv
  have hθ' : IsJordanHom Φ θ' :=
    (IsJordanHom.ofAlgHom (conjUTCorner (hh := hh) g).toAlgHom).comp hθ
  have hY'_entry : ∀ r s : Fin n, matEntry (θ' (diagUnit k 1)) r s =
      if r = k then (if s = k then 1 else 0) else matEntry Y r s := by
    intro r s; apply IdempotentCorner.ext
    have hc := congrFun (congrFun (congrArg Subtype.val
      (cornerEmbed_conjUTCorner (hh := hh) g Y)) r) s
    rw [cornerEmbed_apply] at hc
    change (matEntry (conjUTCorner (hh := hh) g Y) r s).val = _
    rw [hc]; split_ifs with hrk hsk
    · subst hrk; subst hsk; simpa using hgrow k
    · subst hrk; simpa [hsk] using hgrow s
    · exact hgoff r s hrk
  refine ⟨g, ?_⟩
  change DiagFixedUpTo θ' (t + 1)
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hit | hit_eq
  · let Ei := θ (diagUnit i 1)
    have hEi_col : ∀ r : Fin n, matEntry (cornerEmbed (hh := hh) Ei) r k = 0 := by
      intro r; simp only [cornerEmbed_apply]
      by_cases hrt : r.1 < t
      · have h0 := (hP i hit).2 r k (Or.inl hrt)
        have hki : k ≠ i := Fin.ne_of_val_ne (by simp [k]; omega)
        simp [Ei, h0, hki]
      · rcases eq_or_lt_of_le (not_lt.mp hrt) with htr | htr
        · have hrk : r = k := Fin.ext (by simp [k, htr])
          subst hrk; have h0 := (hP i hit).1 k
          have hki : k ≠ i := Fin.ne_of_val_ne (by simp [k]; omega)
          simp [Ei, h0, hki]
        · rw [isUpperTriangular_of_mem Ei (Fin.lt_def.mpr (by simp [k]; omega)),
            IdempotentCorner.val_zero]
    obtain ⟨hEi_off, hEi_k⟩ := hgcol (cornerEmbed (hh := hh) Ei) hEi_col
    have hEi'_off : ∀ r s : Fin n, r ≠ k → matEntry (θ' (diagUnit i 1)) r s = matEntry Ei r s := by
      intro r s hrk; apply IdempotentCorner.ext
      have hc := congrFun (congrFun (congrArg Subtype.val
        (cornerEmbed_conjUTCorner (hh := hh) g Ei)) r) s
      rw [cornerEmbed_apply] at hc; change (matEntry (conjUTCorner (hh := hh) g Ei) r s).val = _
      rw [hc]; exact hEi_off r s hrk
    have hEi'_colk : ∀ r : Fin n, matEntry (θ' (diagUnit i 1)) r k = 0 := by
      intro r; apply IdempotentCorner.ext
      have hc := congrFun (congrFun (congrArg Subtype.val
        (cornerEmbed_conjUTCorner (hh := hh) g Ei)) r) k
      rw [cornerEmbed_apply] at hc; change (matEntry (conjUTCorner (hh := hh) g Ei) r k).val = _
      rw [hc, hEi_k r, IdempotentCorner.val_zero]
    have hEi'_rowk : ∀ s : Fin n, matEntry (θ' (diagUnit i 1)) k s = 0 := by
      intro s
      have hi_idem : IsIdempotentElem (diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) i 1) := by
        change diagUnit i 1 * diagUnit i 1 = diagUnit i 1; rw [diagUnit_mul_diagUnit]; simp
      have hik : k ≠ i := Fin.ne_of_val_ne (by simp [k]; omega)
      have horth1 : diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) k 1 * diagUnit i 1 = 0 := by
        rw [diagUnit_mul_diagUnit]; simp [hik]
      have horth2 : diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) i 1 * diagUnit k 1 = 0 := by
        rw [diagUnit_mul_diagUnit]; simp [hik.symm]
      have hprod0 := (hθ'.map_orthogonal_idempotents hk_idem hi_idem horth1 horth2).2.2.1
      have hentry := congrFun (congrFun (congrArg Subtype.val hprod0) k) s
      change ∑ j : Fin n, matEntry (θ' (diagUnit k 1)) k j * matEntry (θ' (diagUnit i 1)) j s = 0
        at hentry
      rw [Finset.sum_eq_single k] at hentry
      · rw [hY'_entry k k] at hentry; simpa using hentry
      · intro m _ hmk; rw [hY'_entry k m]; simp [hmk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
    · by_cases hrk : r = k
      · subst hrk
        have hki : k ≠ i := Fin.ne_of_val_ne (by simp [k]; omega)
        simp [hEi'_rowk k, hki]
      · rw [hEi'_off r r hrk]; exact (hP i hit).1 r
    · by_cases hrk : r = k
      · subst hrk
        have hki : k ≠ i := Fin.ne_of_val_ne (by simp [k]; omega)
        simp [hEi'_rowk s, hki]
      · by_cases hsk : s = k
        · subst hsk; have hki : k ≠ i := Fin.ne_of_val_ne (by simp [k]; omega)
          simp [hEi'_colk r, hki]
        · rw [hEi'_off r s hrk]
          have hr_ne : r.1 ≠ t := fun heq ↦ hrk (Fin.ext (by simp [k, heq]))
          have hs_ne : s.1 ≠ t := fun heq ↦ hsk (Fin.ext (by simp [k, heq]))
          exact (hP i hit).2 r s (by omega)
  · have hik : i = k := Fin.ext (by simp [k, hit_eq])
    subst hik
    refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
    · rw [hY'_entry r r]; by_cases hrk : r = k
      · simp [hrk]
      · have hne : r.1 ≠ t := fun h ↦ hrk (Fin.ext (by simp [k, h]))
        by_cases hlt : r.1 < t
        · simp [hrk, hY_prev r r (Or.inl hlt)]
        · simp [hrk, hY_gt r (by omega)]
    · rw [hY'_entry r s]; by_cases hrk : r = k
      · simp [hrk]
      · simp only [hrk, ↓reduceIte, false_and]
        have hr_ne : r.1 ≠ t := fun h ↦ hrk (Fin.ext (by simp [k, h]))
        by_cases hsk : s = k
        · rw [hsk]
          by_cases hrt : r.1 < t
          · exact hY_prev r k (Or.inl hrt)
          · have hkr : k < r := Fin.lt_def.mpr
              (Nat.lt_of_le_of_ne (Nat.not_lt.mp hrt) (Ne.symm hr_ne))
            exact isUpperTriangular_of_mem Y hkr
        · have hs_ne : s.1 ≠ t := fun h ↦ hsk (Fin.ext (by simp [k, h]))
          exact hY_prev r s (by omega)

private lemma exists_ut_fix_all_diag {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {h : Φ} {hh : IsIdempotentElem h} (hn : 3 ≤ n)
    (θ : CornerUT Φ n R h hh ≃ CornerUT Φ n S h hh)
    (hθ : IsJordanHom Φ θ) (hθ_symm : IsJordanHom Φ θ.symm)
    (h0_diag : ∀ r : Fin n,
      matEntry (θ (diagUnit ⟨0, by omega⟩ 1)) r r = if r = ⟨0, by omega⟩ then 1 else 0) :
    ∃ g : TauCeti.upperUnitriangularGroup (Fin n) S,
      ∀ i : Fin n, conjUTCorner (hh := hh) g (θ (diagUnit i 1)) = diagUnit i 1 := by
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ g : TauCeti.upperUnitriangularGroup (Fin n) S,
        DiagFixedUpTo (fun X ↦ conjUTCorner (hh := hh) g (θ X)) m := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact diagFixedUpTo_one hn θ h0_diag
      | succ m =>
        obtain ⟨g₁, hg₁⟩ := ih (by omega) (by omega)
        let θ₁ := θ.trans (conjUTCorner (hh := hh) g₁).toEquiv
        have hθ₁ : IsJordanHom Φ θ₁ :=
          (IsJordanHom.ofAlgHom (conjUTCorner (hh := hh) g₁).toAlgHom).comp hθ
        have hθ₁_symm : IsJordanHom Φ θ₁.symm :=
          hθ_symm.comp (IsJordanHom.ofAlgHom (conjUTCorner (hh := hh) g₁).symm.toAlgHom)
        obtain ⟨g₂, hg₂⟩ := diagFixedUpTo_step hn hθ₁ hθ₁_symm (by omega) (by omega) hg₁
        refine ⟨g₂ * g₁, fun i hi ↦ ?_⟩
        have heq : (fun X ↦ conjUTCorner (hh := hh) (g₂ * g₁) (θ X)) =
            (fun X ↦ conjUTCorner (hh := hh) g₂ (θ₁ X)) :=
          funext fun X ↦ conjUTCorner_mul g₂ g₁ (θ X)
        rw [heq]; exact hg₂ i hi
  obtain ⟨g, hg⟩ := hind n (by omega) le_rfl
  refine ⟨g, fun i ↦ ?_⟩
  ext r s
  congr 1
  have h := (hg i i.2).2 r s (Or.inl r.2)
  change matEntry (conjUTCorner (hh := hh) g (θ (diagUnit i 1))) r s =
    matEntry (diagUnit (Φ := Φ) i 1) r s
  rw [h]
  simp only [matEntry, coe_diagUnit, Matrix.single_apply, map_one]
  by_cases hri : r = i
  · by_cases hsi : s = i
    · simp [hri, hsi]
    · simp [hri, hsi, Ne.symm hsi]
  · simp [hri, Ne.symm hri]

/-! ### Lemma 5: Corner Isomorphism Representation -/

private lemma diag_antiComm_diag_eq_strictUnit {S : Type*} [Ring S] [Algebra Φ S]
    (M : upperTriangularAlg Φ n S) (i j : Fin n) (hij : i < j) :
    (diagUnit (Φ := Φ) i 1 * M + M * diagUnit i 1) * diagUnit j 1 +
      diagUnit j 1 * (diagUnit i 1 * M + M * diagUnit i 1) =
    strictUnit i j hij (matEntry M i j) := by
  ext r s
  change matEntry _ r s = matEntry _ r s
  simp only [matEntry_add, diagUnit_mul_apply, mul_diagUnit_apply, one_smul]
  by_cases hri : r = i
  · subst hri
    by_cases hsj : s = j
    · simp [matEntry, coe_strictUnit, hij.ne', hsj]
    · simp [matEntry, coe_strictUnit, hij.ne, hsj, Ne.symm hsj]
  · by_cases hsj : s = j
    · subst hsj; simp [matEntry, coe_strictUnit, hri, Ne.symm hri, hij.ne']
    · by_cases hrj : r = j
      · subst hrj
        by_cases hsi : s = i
        · subst hsi
          simp [matEntry, coe_strictUnit, hij.ne, hij.ne', isUpperTriangular_of_mem M hij]
        · simp [matEntry, coe_strictUnit, hij.ne, hij.ne', hsi]
      · by_cases hsi : s = i
        · subst hsi; simp [matEntry, coe_strictUnit, hrj, hij.ne, hij.ne']
        · simp [matEntry, coe_strictUnit, Ne.symm hri, hsj, hrj]

private def entryLinearMap {R S : Type*} [Ring R] [Algebra Φ R] [Ring S] [Algebra Φ S]
    (θ : upperTriangularAlg Φ n R → upperTriangularAlg Φ n S)
    (hθ : IsJordanHom Φ θ) (i j : Fin n) (hij : i < j) : R →ₗ[Φ] S where
  toFun a := matEntry (θ (strictUnit i j hij a)) i j
  map_add' a b := by rw [strictUnit_add, hθ.map_add, matEntry_add]
  map_smul' c a := by rw [← smul_strictUnit, hθ.map_smul, matEntry_smul, RingHom.id_apply]

private lemma map_strictUnit_of_diag_fixed {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {θ : upperTriangularAlg Φ n R → upperTriangularAlg Φ n S}
    (hθ : IsJordanHom Φ θ) (hdiag : ∀ i : Fin n, θ (diagUnit i 1) = diagUnit i 1)
    (i j : Fin n) (hij : i < j) (a : R) :
    θ (strictUnit i j hij a) = strictUnit i j hij (entryLinearMap θ hθ i j hij a) := by
  have hpre :
      (diagUnit (Φ := Φ) (R := R) i 1 * strictUnit i j hij a +
        strictUnit i j hij a * diagUnit i 1) * diagUnit j 1 +
      diagUnit j 1 * (diagUnit i 1 * strictUnit i j hij a +
        strictUnit i j hij a * diagUnit i 1) =
      strictUnit i j hij a := by
    rw [diag_antiComm_diag_eq_strictUnit]
    exact congrArg (strictUnit i j hij) (by simp [matEntry, coe_strictUnit])
  have hpost := congrArg θ hpre
  rw [hθ.map_antiComm, hθ.map_antiComm, hdiag i, hdiag j, diag_antiComm_diag_eq_strictUnit] at hpost
  exact hpost.symm

private lemma entryLinearMap_bijective {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] (θ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hθ : IsJordanHom Φ θ) (hθ_symm : IsJordanHom Φ θ.symm)
    (hdiag : ∀ i : Fin n, θ (diagUnit i 1) = diagUnit i 1)
    (i j : Fin n) (hij : i < j) :
    Function.Bijective (entryLinearMap θ hθ i j hij) := by
  have hdiag_symm : ∀ k : Fin n, θ.symm (diagUnit k 1) = diagUnit k 1 := fun k ↦ by
    rw [← hdiag k, Equiv.symm_apply_apply]
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨entryLinearMap θ.symm hθ_symm i j hij b, ?_⟩⟩
  · have h1 := map_strictUnit_of_diag_fixed hθ hdiag i j hij a
    have h2 := map_strictUnit_of_diag_fixed hθ hdiag i j hij b
    rw [hab, ← h2] at h1
    simpa using congrFun (congrFun (congrArg Subtype.val (θ.injective h1)) i) j
  · have h1 := map_strictUnit_of_diag_fixed hθ_symm hdiag_symm i j hij b
    have h2 := map_strictUnit_of_diag_fixed hθ hdiag i j hij
      (entryLinearMap θ.symm hθ_symm i j hij b)
    rw [← h1, Equiv.apply_symm_apply] at h2
    simpa using (congrFun (congrFun (congrArg Subtype.val h2) i) j).symm

private lemma entryLinearMap_mul {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {θ : upperTriangularAlg Φ n R → upperTriangularAlg Φ n S}
    (hθ : IsJordanHom Φ θ) (hdiag : ∀ i : Fin n, θ (diagUnit i 1) = diagUnit i 1)
    {i m j : Fin n} (him : i < m) (hmj : m < j) (a b : R) :
    entryLinearMap θ hθ i m him a * entryLinearMap θ hθ m j hmj b =
      entryLinearMap θ hθ i j (him.trans hmj) (a * b) := by
  have hpre :
      strictUnit (Φ := Φ) i m him a * strictUnit m j hmj b +
        strictUnit m j hmj b * strictUnit i m him a =
      strictUnit i j (him.trans hmj) (a * b) := by
    rw [strictUnit_mul_strictUnit, strictUnit_mul_strictUnit,
      dite_eq_left rfl, dite_eq_right (him.trans hmj).ne', add_zero]
  have hpost := congrArg θ hpre
  rw [hθ.map_antiComm, map_strictUnit_of_diag_fixed hθ hdiag i m him,
    map_strictUnit_of_diag_fixed hθ hdiag m j hmj,
    map_strictUnit_of_diag_fixed hθ hdiag i j (him.trans hmj),
    strictUnit_mul_strictUnit, strictUnit_mul_strictUnit,
    dite_eq_left rfl, dite_eq_right (him.trans hmj).ne', add_zero] at hpost
  simpa using congrFun (congrFun (congrArg Subtype.val hpost) i) j

private lemma exists_corner_algEquiv_of_diag_fixed {R S : Type*} [Ring R] [Algebra Φ R]
    [Ring S] [Algebra Φ S] {h : Φ} {hh : IsIdempotentElem h} (hn : 3 ≤ n)
    (θ₁ : CornerUT Φ n R h hh ≃ CornerUT Φ n S h hh)
    (hθ₁ : IsJordanHom Φ θ₁) (hθ₁_symm : IsJordanHom Φ θ₁.symm)
    (hdiag : ∀ i : Fin n, θ₁ (diagUnit i 1) = diagUnit i 1) :
    ∃ (ψ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh) (d : Fin n → Sˣ),
      ∀ X : CornerUT Φ n R h hh,
        conjDiagCorner (hh := hh) d (θ₁ X) = liftAlgHom ψ.toAlgHom X := by
  have hsuper_unit : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      IsUnit (entryLinearMap θ₁ hθ₁ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) 1) := by
    intro i hi
    let j : Fin n := ⟨i.1 + 1, hi⟩
    by_cases hi0 : 0 < i.1
    · let i0 : Fin n := ⟨0, by omega⟩
      have hi0i : i0 < i := Fin.lt_def.mpr (by simp [i0]; omega)
      have hij : i < j := Nat.lt_succ_self i.1
      exact (bijective_mul_triple_isUnit
        (f := (entryLinearMap θ₁ hθ₁ i0 i hi0i).toAddMonoidHom)
        (g := (entryLinearMap θ₁ hθ₁ i j hij).toAddMonoidHom)
        (k := (entryLinearMap θ₁ hθ₁ i0 j (hi0i.trans hij)).toAddMonoidHom)
        (entryLinearMap_bijective θ₁ hθ₁ hθ₁_symm hdiag i0 i hi0i)
        (entryLinearMap_bijective θ₁ hθ₁ hθ₁_symm hdiag i j hij)
        (entryLinearMap_bijective θ₁ hθ₁ hθ₁_symm hdiag i0 j (hi0i.trans hij))
        (entryLinearMap_mul hθ₁ hdiag hi0i hij)).2
    · let ilast : Fin n := ⟨n - 1, by omega⟩
      have hij : i < j := Nat.lt_succ_self i.1
      have hjlast : j < ilast := Fin.lt_def.mpr (by simp [j, ilast]; omega)
      exact (bijective_mul_triple_isUnit
        (f := (entryLinearMap θ₁ hθ₁ i j hij).toAddMonoidHom)
        (g := (entryLinearMap θ₁ hθ₁ j ilast hjlast).toAddMonoidHom)
        (k := (entryLinearMap θ₁ hθ₁ i ilast (hij.trans hjlast)).toAddMonoidHom)
        (entryLinearMap_bijective θ₁ hθ₁ hθ₁_symm hdiag i j hij)
        (entryLinearMap_bijective θ₁ hθ₁ hθ₁_symm hdiag j ilast hjlast)
        (entryLinearMap_bijective θ₁ hθ₁ hθ₁_symm hdiag i ilast (hij.trans hjlast))
        (entryLinearMap_mul hθ₁ hdiag hij hjlast)).1
  let u : (i : Fin n) → (hi : i.1 + 1 < n) → (IdempotentCorner Φ S h hh)ˣ :=
    fun i hi ↦ (hsuper_unit i hi).unit
  obtain ⟨d, hd⟩ := exists_diag_normalize_superdiag (Φ := Φ) (S := S) hh u
  let θ₂ := θ₁.trans (conjDiagCorner (hh := hh) d).toEquiv
  have hθ₂ : IsJordanHom Φ θ₂ :=
    (IsJordanHom.ofAlgHom (conjDiagCorner (hh := hh) d).toAlgHom).comp hθ₁
  have hθ₂_symm : IsJordanHom Φ θ₂.symm :=
    hθ₁_symm.comp (IsJordanHom.ofAlgHom (conjDiagCorner (hh := hh) d).symm.toAlgHom)
  have hdiag₂ : ∀ i : Fin n, θ₂ (diagUnit i 1) = diagUnit i 1 := by
    intro i; apply cornerEmbed_injective
    have hc : cornerEmbed (hh := hh) (θ₂ (diagUnit i 1)) =
        conjDiagUnits d (cornerEmbed (hh := hh) (θ₁ (diagUnit i 1))) :=
      cornerEmbed_conjDiagCorner d (θ₁ (diagUnit i 1))
    rw [hc, hdiag i, cornerEmbed_diagUnit]
    ext r s; simp only [conjDiagUnits_apply, coe_diagUnit, Matrix.single_apply]
    split_ifs with hrs
    · rcases hrs with ⟨rfl, rfl⟩
      rw [← Algebra.commutes (1 * h) (d i : S), mul_assoc ((algebraMap Φ S) (1 * h)),
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · simp
  have hsuper_one : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      entryLinearMap θ₂ hθ₂ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) 1 = 1 := by
    intro i hi; apply IdempotentCorner.ext
    have h2 := map_strictUnit_of_diag_fixed hθ₁ hdiag i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) 1
    have h3 : cornerEmbed (hh := hh)
        (θ₂ (strictUnit i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) 1)) =
        strictUnit i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) (algebraMap Φ S h) := by
      change cornerEmbed (hh := hh) (conjDiagCorner (hh := hh) d
        (θ₁ (strictUnit i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) 1))) = _
      rw [cornerEmbed_conjDiagCorner, h2, cornerEmbed_strictUnit]; exact hd i hi
    simpa [entryLinearMap] using
      congrFun (congrFun (congrArg Subtype.val h3) i) ⟨i.1 + 1, hi⟩
  have hall_one : ∀ (k : ℕ) (i j : Fin n) (hij : i < j), j.1 - i.1 = k + 1 →
      entryLinearMap θ₂ hθ₂ i j hij 1 = 1 := by
    intro k; induction k with
    | zero =>
      intro i j hij hdiff
      revert hij
      have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hj_eq]
      exact fun _ ↦ hsuper_one i (by omega)
    | succ k ih =>
      intro i j hij hdiff
      let m : Fin n := ⟨i.1 + 1, by omega⟩
      have him : i < m := Nat.lt_succ_self i.1
      have hmj : m < j := Fin.lt_def.mpr (by simp [m]; omega)
      have hmul := entryLinearMap_mul hθ₂ hdiag₂ him hmj (1 : IdempotentCorner Φ R h hh) 1
      rw [mul_one, hsuper_one i m.2, ih m j hmj (by simp [m]; omega), one_mul] at hmul
      exact hmul.symm
  let i0 : Fin n := ⟨0, by omega⟩; let ilast : Fin n := ⟨n - 1, by omega⟩
  have hi0last : i0 < ilast := Fin.lt_def.mpr (by simp [i0, ilast]; omega)
  have hall_eq : ∀ (i j : Fin n) (hij : i < j) (a : IdempotentCorner Φ R h hh),
      entryLinearMap θ₂ hθ₂ i j hij a = entryLinearMap θ₂ hθ₂ i0 ilast hi0last a := by
    intro i j hij a
    have hstep_left : ∀ (i' j' : Fin n) (hij' : i' < j') (hi'0 : 0 < i'.1),
        entryLinearMap θ₂ hθ₂ i' j' hij' a =
          entryLinearMap θ₂ hθ₂ i0 j' ((Fin.lt_def.mpr hi'0).trans hij') a := by
      intro i' j' hij' hi'0
      have hi0i' : i0 < i' := Fin.lt_def.mpr (by simp [i0]; omega)
      have hmul := entryLinearMap_mul hθ₂ hdiag₂ hi0i' hij' 1 a
      rw [one_mul, hall_one (i'.1 - i0.1 - 1) i0 i' hi0i' (by simp [i0]; omega), one_mul] at hmul
      exact hmul
    have hstep_right : ∀ (i' j' : Fin n) (hij' : i' < j') (hj'last : j'.1 < n - 1),
        entryLinearMap θ₂ hθ₂ i' j' hij' a =
          entryLinearMap θ₂ hθ₂ i' ilast
            (hij'.trans (Fin.lt_def.mpr (by simp [ilast]; omega))) a := by
      intro i' j' hij' hj'last
      have hj'l : j' < ilast := Fin.lt_def.mpr (by simp [ilast]; omega)
      have hmul := entryLinearMap_mul hθ₂ hdiag₂ hij' hj'l a 1
      rw [mul_one, hall_one (ilast.1 - j'.1 - 1) j' ilast hj'l (by simp [ilast]; omega),
        mul_one] at hmul
      exact hmul
    by_cases hi0 : 0 < i.1
    · rw [hstep_left i j hij hi0]
      by_cases hjlast : j.1 < n - 1
      · exact hstep_right i0 j ((Fin.lt_def.mpr hi0).trans hij) hjlast
      · have hj_eq : j = ilast := Fin.ext (by simp [ilast]; omega); subst hj_eq; rfl
    · have hi_eq : i = i0 := Fin.ext (by simp [i0]; omega); subst hi_eq
      by_cases hjlast : j.1 < n - 1
      · exact hstep_right i0 j hij hjlast
      · have hj_eq : j = ilast := Fin.ext (by simp [ilast]; omega); subst hj_eq; rfl
  let χ := entryLinearMap θ₂ hθ₂ i0 ilast hi0last
  let eχ := LinearEquiv.ofBijective χ
    (entryLinearMap_bijective θ₂ hθ₂ hθ₂_symm hdiag₂ i0 ilast hi0last)
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
  have hi1last : i1 < ilast := Fin.lt_def.mpr (by simp [i1, ilast]; omega)
  let ψ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh :=
    { eχ with
      map_mul' := fun a b ↦ by
        change χ (a * b) = χ a * χ b
        have hmul := entryLinearMap_mul hθ₂ hdiag₂ hi01 hi1last a b
        rw [hall_eq i0 i1 hi01 a, hall_eq i1 ilast hi1last b] at hmul; exact hmul.symm
      commutes' := fun c ↦ by
        change χ (c • 1) = c • 1
        rw [map_smul,
          hall_one (ilast.1 - i0.1 - 1) i0 ilast hi0last (by simp [i0, ilast]; omega)] }
  refine ⟨ψ, d, fun X ↦ ?_⟩
  change θ₂ X = liftAlgHom ψ.toAlgHom X
  rw [eq_sum_diag_add_strict_choose X, hθ₂.map_add, map_add,
    hθ₂.map_finset_sum, hθ₂.map_finset_sum, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hda : diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) a
        (Classical.choose (diag_mem_range X a)) =
        Classical.choose (diag_mem_range X a) • diagUnit a 1 := by simp
    rw [hda, hθ₂.map_smul, map_smul, hdiag₂ a]
    congr 1; ext r s
    simp only [liftAlgHom_apply, coe_diagUnit, Matrix.single_apply]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_strictUnit_of_diag_fixed hθ₂ hdiag₂, hall_eq]
    ext r s
    simp only [liftAlgHom_apply, coe_strictUnit, Matrix.single_apply]
    split_ifs <;> simp [ψ, eχ, χ]

/-- Lemma 5: Given an idempotent $h \in \Phi$ and a Jordan isomorphism
$\varphi : T(R) \to T(S)$ sending $e_{11}(h)$ to a matrix with diagonal $(h, 0, \dots, 0)$, there
exist a corner isomorphism $\psi : hR \simeqₐ[\Phi] hS$ and invertible elements
$g_1 \in UT(n, S)$, $g_2 \in \mathrm{Diag}(S^\times)$ such that
$\varphi(h M) = \widehat{g}_1 \widehat{g}_2 \widetilde{\psi}(M)$ for all $M \in T(R)$. -/
theorem lemma5_corner_iso {n : ℕ} (hn : 3 ≤ n)
    {R : Type*} [Ring R] [Algebra Φ R]
    {S : Type*} [Ring S] [Algebra Φ S]
    (h : Φ) (hh : IsIdempotentElem h)
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    (hdiag0 : diagScalar (φ (diagUnit ⟨0, by omega⟩ h)) ⟨0, by omega⟩ = h)
    (hdiag_other : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      diagScalar (φ (diagUnit ⟨0, by omega⟩ h)) i = 0) :
    ∃ (ψ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
      (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ),
      ∀ M : upperTriangularAlg Φ n R,
        φ (h • M) = conjUnitriangular g₁ (conjDiagUnits g₂ (liftCornerAlgHom ψ.toAlgHom M)) := by
  let θ := cornerJordanEquiv φ hφ hφ_symm hh
  have hθ := cornerJordanEquiv_isJordanHom φ hφ hφ_symm hh
  have hθ_symm := cornerJordanEquiv_isJordanHom φ.symm hφ_symm hφ hh
  have h0_diag : ∀ r : Fin n,
      matEntry (θ (diagUnit ⟨0, by omega⟩ 1)) r r = if r = ⟨0, by omega⟩ then 1 else 0 := by
    intro r; apply IdempotentCorner.ext
    have hc := congrFun (congrFun (congrArg Subtype.val
      (cornerEmbed_cornerJordanEquiv φ hφ hφ_symm hh (diagUnit ⟨0, by omega⟩ 1))) r) r
    rw [cornerEmbed_apply, cornerEmbed_diagUnit, one_mul,
      ← algebraMap_diagScalar (φ (diagUnit ⟨0, by omega⟩ h)) r] at hc
    rw [hc]
    split_ifs with hr0
    · subst hr0; rw [hdiag0]; rfl
    · rw [hdiag_other r hr0, map_zero]; rfl
  obtain ⟨g₁, hg₁⟩ := exists_ut_fix_all_diag hn θ hθ hθ_symm h0_diag
  let θ₁ := θ.trans (conjUTCorner (hh := hh) g₁).toEquiv
  have hθ₁ : IsJordanHom Φ θ₁ :=
    (IsJordanHom.ofAlgHom (conjUTCorner (hh := hh) g₁).toAlgHom).comp hθ
  have hθ₁_symm : IsJordanHom Φ θ₁.symm :=
    hθ_symm.comp (IsJordanHom.ofAlgHom (conjUTCorner (hh := hh) g₁).symm.toAlgHom)
  obtain ⟨ψ, g₂, hψ⟩ := exists_corner_algEquiv_of_diag_fixed hn θ₁ hθ₁ hθ₁_symm hg₁
  refine ⟨ψ, g₁⁻¹, g₂⁻¹, fun M ↦ ?_⟩
  have hproj : cornerEmbed (hh := hh) (liftAlgHom ψ.toAlgHom (cornerProject (hh := hh) M)) =
      liftCornerAlgHom ψ.toAlgHom M := by ext i j; rfl
  have hstep := congrArg (cornerEmbed (hh := hh)) (hψ (cornerProject (hh := hh) M))
  change cornerEmbed (hh := hh) (conjDiagCorner (hh := hh) g₂
    (conjUTCorner (hh := hh) g₁ (θ (cornerProject (hh := hh) M)))) = _ at hstep
  rw [cornerEmbed_conjDiagCorner, cornerEmbed_conjUTCorner,
    cornerEmbed_cornerJordanEquiv, cornerEmbed_cornerProject_eq_smul, hproj] at hstep
  have huniv1 : conjDiagUnits (Φ := Φ) g₂⁻¹
      (conjDiagUnits g₂ (conjUnitriangular g₁ (φ (h • M)))) =
      conjUnitriangular g₁ (φ (h • M)) := by
    rw [← AlgEquiv.trans_apply, ← conjDiagUnits_mul, inv_mul_cancel, conjDiagUnits_one]
    rfl
  have huniv2 : conjUnitriangular (Φ := Φ) g₁⁻¹
      (conjUnitriangular g₁ (φ (h • M))) = φ (h • M) := by
    rw [← AlgEquiv.trans_apply, ← conjUnitriangular_mul, inv_mul_cancel, conjUnitriangular_one]
    rfl
  calc
    φ (h • M) = conjUnitriangular g₁⁻¹ (conjUnitriangular g₁ (φ (h • M))) := huniv2.symm
    _ = conjUnitriangular g₁⁻¹
          (conjDiagUnits g₂⁻¹ (conjDiagUnits g₂ (conjUnitriangular g₁ (φ (h • M))))) := by
        rw [huniv1]
    _ = conjUnitriangular g₁⁻¹ (conjDiagUnits g₂⁻¹ (liftCornerAlgHom ψ.toAlgHom M)) := by
        rw [hstep]

/-! ### Lemma 6 and Theorem 2: Corner Anti-Isomorphism and Full Decomposition -/

/-- Lemma 6: Given an idempotent $f \in \Phi$ and a Jordan isomorphism
$\varphi : T(R) \to T(S)$ sending $e_{11}(f)$ to a matrix with diagonal $(0, \dots, 0, f)$, there
exist a corner anti-isomorphism $\psi : fR \simeqₐ[\Phi] (fS)^{\mathrm{op}}$ and invertible
elements $g_1 \in UT(n, S)$, $g_2 \in \mathrm{Diag}(S^\times)$ such that
$\varphi(f M) = \widehat{g}_1 \widehat{g}_2 \widetilde{\psi}(M)$ for all $M \in T(R)$. -/
theorem lemma6_corner_antiIso {n : ℕ} (hn : 3 ≤ n)
    {R : Type*} [Ring R] [Algebra Φ R]
    {S : Type*} [Ring S] [Algebra Φ S] [FaithfulSMul Φ S]
    (f : Φ) (hf : IsIdempotentElem f)
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    (hdiag_last : diagScalar (φ (diagUnit ⟨0, by omega⟩ f)) ⟨n - 1, by omega⟩ = f)
    (hdiag_other : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ →
      diagScalar (φ (diagUnit ⟨0, by omega⟩ f)) i = 0) :
    ∃ (ψ : IdempotentCorner Φ R f hf ≃ₐ[Φ] (IdempotentCorner Φ S f hf)ᵐᵒᵖ)
      (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ),
      ∀ M : upperTriangularAlg Φ n R,
        φ (f • M) =
          conjUnitriangular g₁ (conjDiagUnits g₂ (liftAntiCornerAlgHom ψ.toAlgHom M)) := by
  let τ := antiTranspose Φ n S
  let π : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n Sᵐᵒᵖ :=
    { toFun := fun M ↦ MulOpposite.unop (τ (φ M))
      invFun := fun N ↦ φ.symm (τ.symm (MulOpposite.op N))
      left_inv := fun M ↦ by simp
      right_inv := fun N ↦ by simp }
  let antiFwd : upperTriangularAlg Φ n S →ₗ[Φ] upperTriangularAlg Φ n Sᵐᵒᵖ :=
    { toAddHom :=
        { toFun := fun X ↦ MulOpposite.unop (τ X), map_add' := fun X Y ↦ by simp [map_add] }
      map_smul' := fun c X ↦ by simp [map_smul] }
  let antiBwd : upperTriangularAlg Φ n Sᵐᵒᵖ →ₗ[Φ] upperTriangularAlg Φ n S :=
    { toAddHom :=
        { toFun := fun Y ↦ τ.symm (MulOpposite.op Y), map_add' := fun X Y ↦ by simp [map_add] }
      map_smul' := fun c X ↦ by simp [map_smul] }
  have hπ : IsJordanHom Φ π :=
    (IsJordanHom.ofAntiLinear (f := antiFwd) (fun X Y ↦ by simp [antiFwd, map_mul])).comp hφ
  have hπ_symm : IsJordanHom Φ π.symm :=
    hφ_symm.comp (IsJordanHom.ofAntiLinear (f := antiBwd) (fun X Y ↦ by simp [antiBwd, map_mul]))
  have hπ_diag0 : diagScalar (π (diagUnit ⟨0, by omega⟩ f)) ⟨0, by omega⟩ = f := by
    rw [diagScalar_eq_iff]
    change MulOpposite.op
      (matEntry (φ (diagUnit ⟨0, by omega⟩ f)) (⟨0, by omega⟩ : Fin n).rev
        (⟨0, by omega⟩ : Fin n).rev) = MulOpposite.op (algebraMap Φ S f)
    have hrev0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
    simp only [hrev0, ← algebraMap_diagScalar, hdiag_last]
  have hπ_other : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      diagScalar (π (diagUnit ⟨0, by omega⟩ f)) i = 0 := by
    intro i hi0; rw [diagScalar_eq_iff]
    change MulOpposite.op (matEntry (φ (diagUnit ⟨0, by omega⟩ f)) i.rev i.rev) =
      MulOpposite.op (algebraMap Φ S 0)
    have hrev_ne : i.rev ≠ ⟨n - 1, by omega⟩ := by
      intro heq; apply hi0
      have h0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
      exact Fin.rev_injective (heq.trans h0.symm)
    simp only [← algebraMap_diagScalar, hdiag_other i.rev hrev_ne, map_zero]
  obtain ⟨χ, g₁', g₂', hχ⟩ := lemma5_corner_iso hn f hf π hπ hπ_symm hπ_diag0 hπ_other
  obtain ⟨g₁, hg₁⟩ := antiTranspose_conjUnitriangular (Φ := Φ) (n := n) (S := S) g₁'
  obtain ⟨g₂, hg₂⟩ := antiTranspose_conjDiagUnits (Φ := Φ) (n := n) (S := S) g₂'
  refine ⟨χ.trans (oppositeCornerEquiv Φ S f hf), g₁, g₂, fun M ↦ ?_⟩
  have hstep := congrArg (fun N ↦ τ.symm (MulOpposite.op N)) (hχ M)
  have hlhs : τ.symm (MulOpposite.op (π (f • M))) = φ (f • M) := by
    change τ.symm (MulOpposite.op (MulOpposite.unop (τ (φ (f • M))))) = φ (f • M); simp
  have hunop_unlift (N : upperTriangularAlg Φ n Sᵐᵒᵖ) :
      N = MulOpposite.unop (τ (τ.symm (MulOpposite.op N))) := by simp
  rw [hlhs,
    hunop_unlift (conjDiagUnits g₂' (liftCornerAlgHom χ.toAlgHom M)),
    hg₁,
    hunop_unlift (liftCornerAlgHom χ.toAlgHom M),
    hg₂, antiTranspose_liftCornerAlgHom] at hstep
  exact hstep

/-- Theorem 2: Let $R$ and $S$ be associative unital $\Phi$-algebras and
$n \ge 3$. For every $\Phi$-linear Jordan isomorphism $\varphi : T(R) \to T(S)$, there exist an
idempotent $h \in \Phi$, a corner isomorphism $\psi_1 : hR \simeqₐ[\Phi] hS$, a corner
anti-isomorphism $\psi_2 : (1 - h)R \simeqₐ[\Phi] ((1 - h)S)^{\mathrm{op}}$, and invertible
elements $g_1 \in UT(n, S)$ and $g_2 \in \mathrm{Diag}(S^\times)$ such that
$\varphi = \widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 + \widetilde{\psi}_2)$. -/
theorem theorem2_jordan_isomorphism {n : ℕ} (hn : 3 ≤ n)
    {R : Type*} [Ring R] [Algebra Φ R]
    {S : Type*} [Ring S] [Algebra Φ S] [FaithfulSMul Φ S]
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm) :
    ∃ (h : Φ) (hh : IsIdempotentElem h)
      (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
      (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
        (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
      (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ),
      ∀ M : upperTriangularAlg Φ n R,
        φ M = conjUnitriangular g₁ (conjDiagUnits g₂
          (liftCornerAlgHom ψ₁.toAlgHom M + liftAntiCornerAlgHom ψ₂.toAlgHom M)) := by
  obtain ⟨h, hh, h0, hmid, hlast⟩ := lemma4_idempotent_diag hn φ hφ hφ_symm
  have hsmul_h : diagUnit (Φ := Φ) (n := n) (R := R) ⟨0, by omega⟩ h =
      h • diagUnit (n := n) ⟨0, by omega⟩ 1 := by
    rw [smul_diagUnit, mul_one]
  have hsmul_f : diagUnit (Φ := Φ) (n := n) (R := R) ⟨0, by omega⟩ (1 - h) =
      (1 - h) • diagUnit (n := n) ⟨0, by omega⟩ 1 := by
    rw [smul_diagUnit, mul_one]
  have hh_diag0 : diagScalar (φ (diagUnit ⟨0, by omega⟩ h)) ⟨0, by omega⟩ = h := by
    rw [hsmul_h, hφ.map_smul, diagScalar_smul, h0, hh.eq]
  have hh_other : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      diagScalar (φ (diagUnit ⟨0, by omega⟩ h)) i = 0 := by
    intro i hi0; rw [hsmul_h, hφ.map_smul, diagScalar_smul]
    rcases i with ⟨ival, hisLt⟩
    by_cases hilast : (⟨ival, hisLt⟩ : Fin n) = ⟨n - 1, by omega⟩
    · rw [hilast, hlast, mul_sub, mul_one, hh.eq, sub_self]
    · have hi0' : 0 < ival :=
        Nat.pos_of_ne_zero (fun hzero ↦ hi0 (Fin.ext (by simp [hzero])))
      have hilast' : ival < n - 1 :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt hisLt)
          (fun heq ↦ hilast (Fin.ext (by simp [heq])))
      rw [hmid ⟨ival, hisLt⟩ hi0' hilast', mul_zero]
  have hf_last : diagScalar (φ (diagUnit ⟨0, by omega⟩ (1 - h))) ⟨n - 1, by omega⟩ = 1 - h := by
    rw [hsmul_f, hφ.map_smul, diagScalar_smul, hlast, hh.one_sub.eq]
  have hf_other : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ →
      diagScalar (φ (diagUnit ⟨0, by omega⟩ (1 - h))) i = 0 := by
    intro i hilast; rw [hsmul_f, hφ.map_smul, diagScalar_smul]
    rcases i with ⟨ival, hisLt⟩
    by_cases hi0 : (⟨ival, hisLt⟩ : Fin n) = ⟨0, by omega⟩
    · rw [hi0, h0, sub_mul, one_mul, hh.eq, sub_self]
    · have hi0' : 0 < ival :=
        Nat.pos_of_ne_zero (fun hzero ↦ hi0 (Fin.ext (by simp [hzero])))
      have hilast' : ival < n - 1 :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt hisLt)
          (fun heq ↦ hilast (Fin.ext (by simp [heq])))
      rw [hmid ⟨ival, hisLt⟩ hi0' hilast', mul_zero]
  obtain ⟨ψ₁, g₁', u₁, hψ₁⟩ :=
    lemma5_corner_iso hn h hh φ hφ hφ_symm hh_diag0 hh_other
  obtain ⟨ψ₂, g₂', u₂, hψ₂⟩ :=
    lemma6_corner_antiIso hn (1 - h) hh.one_sub φ hφ hφ_symm hf_last hf_other
  refine ⟨h, hh, ψ₁, ψ₂, glueUT hh g₁' g₂', glueDiagUnits hh u₁ u₂, fun M ↦ ?_⟩
  have hM_decomp : h • M + (1 - h) • M = M := by
    rw [← add_smul, add_sub_cancel, one_smul]
  have hA : ∀ i j : Fin n,
      algebraMap Φ S h * matEntry (liftCornerAlgHom ψ₁.toAlgHom M) i j =
      matEntry (liftCornerAlgHom ψ₁.toAlgHom M) i j :=
    fun i j ↦ (ψ₁ (IdempotentCorner.proj (hh := hh) (matEntry M i j))).mul_val
  have hB : ∀ i j : Fin n,
      algebraMap Φ S (1 - h) * matEntry (liftAntiCornerAlgHom ψ₂.toAlgHom M) i j =
      matEntry (liftAntiCornerAlgHom ψ₂.toAlgHom M) i j :=
    fun i j ↦ (MulOpposite.unop
      (ψ₂ (IdempotentCorner.proj (hh := hh.one_sub) (matEntry M j.rev i.rev)))).mul_val
  calc
    φ M = φ (h • M + (1 - h) • M) := by rw [hM_decomp]
    _ = φ (h • M) + φ ((1 - h) • M) := hφ.map_add _ _
    _ = conjUnitriangular g₁' (conjDiagUnits u₁ (liftCornerAlgHom ψ₁.toAlgHom M)) +
          conjUnitriangular g₂' (conjDiagUnits u₂ (liftAntiCornerAlgHom ψ₂.toAlgHom M)) := by
        rw [hψ₁ M, hψ₂ M]
    _ = conjUnitriangular (glueUT hh g₁' g₂')
          (conjDiagUnits (glueDiagUnits hh u₁ u₂)
            (liftCornerAlgHom ψ₁.toAlgHom M + liftAntiCornerAlgHom ψ₂.toAlgHom M)) :=
        (conj_glue_orth hh g₁' g₂' u₁ u₂ _ _ hA hB).symm

end JordanIsomorphisms

end Papers.arxiv_2607_06418
