module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.CharacteristicPAndGalois
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Ring

/-!
# Frobenius Orbits in Finite Fields and Galois Groups of Rational Summands

This module complements `Papers.arxiv_2609_09222.CharacteristicPAndGalois` by formalizing the
Frobenius-orbit characterization of finite-field Wedderburn summands, the explicit stabilizer and
double-quotient presentation of the rational Galois group of a Wedderburn summand, and the general
and odd-prime cyclic Galois group statements in `arXiv:2609.09222`:

1. **Finite-field Frobenius orbits (Section 14.1, Proposition 14.1)**:
   proves that for a finite field $K = \mathbb{F}_q$ and any $x \in \overline{K}$, the Galois
   orbit `galoisOrbit K x` coincides with the Frobenius orbit $\{x^{q^m} : m \in \mathbb{N}\}$
   (`galoisOrbit_eq_frobeniusOrbit_of_finiteField`), and packages the semisimple decomposition,
   Frobenius-orbit characterization, and extension degrees $\mathbb{F}_{q^d}$
   (`prop_finiteField_semisimple_frobenius`).
2. **Galois group stabilizer and double quotient (Section 17, Proposition 17.1)**:
   characterizes `MonoidHom.ker (galoisCyclotomicToOrbitQuotient)`
   explicitly as the stabilizer $\{a \in (\mathbb{Z}/|G|\mathbb{Z})^\times : \lambda_{\chi^a} =
   \lambda_\chi\}$ (`mem_ker_galoisCyclotomicToOrbitQuotient_iff`,
   `exists_char_ker_eq_stabilizer`), and establishes the Noether third-isomorphism double quotient
   $$\bigl[(\mathbb{Z}/|G|\mathbb{Z})^\times / \langle -1 \rangle\bigr] \big/
   \bigl[\mathrm{Stab}(\lambda_{\mathcal{O}}) / \langle -1 \rangle\bigr] \;\simeq^*\;
   \mathrm{Gal}(L_{\mathcal{O}} / \mathbb{Q})$$
   (`galoisGroup_orbitQuotient_equiv_doubleQuotient`).
3. **Maximal real cyclotomic Galois groups (Section 17, Example 17.2)**: proves
   $(\mathbb{Z}/d\mathbb{Z})^\times / \langle -1 \rangle \simeq^*
   \mathrm{Gal}(\mathbb{Q}(\zeta_d)^+ / \mathbb{Q})$ for every $d \ge 1$
   (`galoisGroup_maximalRealSubfield_equiv`), and deduces that for any odd prime $p \ge 3$ both
   groups are cyclic of order $(p - 1)/2$ (`example_galoisGroup_odd_prime`).

## Main declarations

- `Papers.arxiv_2609_09222.galoisOrbit_eq_frobeniusOrbit_of_finiteField`,
  `Papers.arxiv_2609_09222.prop_finiteField_semisimple_frobenius`.
- `Papers.arxiv_2609_09222.mem_ker_galoisCyclotomicToOrbitQuotient_iff`,
  `Papers.arxiv_2609_09222.exists_char_ker_eq_stabilizer`,
  `Papers.arxiv_2609_09222.galoisGroup_orbitQuotient_equiv_doubleQuotient`.
- `Papers.arxiv_2609_09222.galoisGroup_maximalRealSubfield_equiv`,
  `Papers.arxiv_2609_09222.example_galoisGroup_odd_prime`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections 14.1
and 17):
- Proposition 14.1: `galoisOrbit_eq_frobeniusOrbit_of_finiteField`,
  `prop_finiteField_semisimple_frobenius`.
- Proposition 17.1: `mem_ker_galoisCyclotomicToOrbitQuotient_iff`,
  `exists_char_ker_eq_stabilizer`, `galoisGroup_orbitQuotient_equiv_doubleQuotient`.
- Example 17.2: `galoisGroup_maximalRealSubfield_equiv`, `example_galoisGroup_odd_prime`.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 14.1: Finite-Field Frobenius Orbits (Proposition 14.1) -/

section FiniteFieldFrobenius

private lemma mem_range_algebraMap_of_pow_card_eq_self (K : Type*) [Field K] [Fintype K]
    {c : AlgebraicClosure K} (hc : c ^ Fintype.card K = c) :
    c ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
  classical
  let q := Fintype.card K
  let i : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let f : (AlgebraicClosure K)[X] := X ^ q - X
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq_gt
  let imgK : Finset (AlgebraicClosure K) := (Finset.univ : Finset K).image i
  have himg_sub : imgK ⊆ f.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot, eval_sub, eval_pow, eval_X,
      ← map_pow, FiniteField.pow_card, sub_self]
  have hf_deg : f.natDegree ≤ q :=
    (Polynomial.natDegree_sub_le (X ^ q) X).trans (by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact max_le le_rfl hq_gt.le)
  have hroots_card : f.roots.toFinset.card ≤ q :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hf_deg)
  have himg_card : imgK.card = q := by
    rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ]
  have himg_eq : imgK = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hc_mem : c ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot, eval_sub, eval_pow, eval_X, hc, sub_self]
  rw [← himg_eq, Finset.mem_image] at hc_mem
  rcases hc_mem with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Proposition 14.1: over a finite field $K = \mathbb{F}_q$, the Galois orbit
`galoisOrbit K x` of any element $x \in \overline{K}$ coincides with its Frobenius orbit
$\{x^{q^m} : m \in \mathbb{N}\}$. -/
theorem galoisOrbit_eq_frobeniusOrbit_of_finiteField (K : Type*) [Field K] [Fintype K]
    (x : AlgebraicClosure K) :
    ∀ y : AlgebraicClosure K, y ∈ galoisOrbit K x ↔ ∃ m : ℕ, y = x ^ (Fintype.card K ^ m) := by
  classical
  let p := ringChar K
  let q := Fintype.card K
  have hcard := FiniteField.card K p
  obtain ⟨n, hp_prime, hq_eq⟩ := hcard
  have : CharP K p := ringChar.charP K
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have : ExpChar (AlgebraicClosure K) p := .prime hp_prime
  let frobK : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
    { toRingHom := iterateFrobenius (AlgebraicClosure K) p (n : ℕ)
      commutes' := fun c ↦ by
        change (algebraMap K (AlgebraicClosure K) c) ^ p ^ (n : ℕ) = _
        rw [← hq_eq, ← map_pow, FiniteField.pow_card] }
  have hfrob_apply : ∀ z : AlgebraicClosure K, frobK z = z ^ q := fun z ↦ by
    change z ^ p ^ (n : ℕ) = z ^ Fintype.card K
    rw [hq_eq]
  let frobPow : ℕ → (AlgebraicClosure K →ₐ[K] AlgebraicClosure K) :=
    Nat.rec (AlgHom.id K _) (fun _ f ↦ frobK.comp f)
  have hfrobPow_apply : ∀ (m : ℕ) (z : AlgebraicClosure K), frobPow m z = z ^ (q ^ m) := by
    intro m z
    induction m with
    | zero => simp [frobPow]
    | succ m ih =>
      change frobK (frobPow m z) = _
      rw [ih, hfrob_apply, ← pow_mul, pow_succ]
  have hback : ∀ m : ℕ, x ^ (q ^ m) ∈ galoisOrbit K x := fun m ↦ by
    rw [mem_galoisOrbit_iff_minpoly_eq]
    have hroot : Polynomial.aeval (x ^ (q ^ m)) (minpoly K x) = 0 := by
      rw [← hfrobPow_apply m x, Polynomial.aeval_algHom_apply, minpoly.aeval K x, map_zero]
    exact minpoly.eq_of_root (Algebra.IsAlgebraic.isAlgebraic x) hroot
  intro y
  refine ⟨fun hy ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ hback m⟩
  let S : Finset (AlgebraicClosure K) :=
    (galoisOrbit K x).filter (fun z ↦ ∃ m : ℕ, z = x ^ (q ^ m))
  have hmem_S : ∀ z : AlgebraicClosure K, z ∈ S ↔ ∃ m : ℕ, z = x ^ (q ^ m) := fun z ↦ by
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨m, rfl⟩
    exact hback m
  have hS_img_sub : S.image frobK ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    obtain ⟨m, rfl⟩ := (hmem_S w).mp hw
    rw [hmem_S]
    refine ⟨m + 1, ?_⟩
    rw [hfrob_apply, ← pow_mul, pow_succ]
  have hfrob_inj : Function.Injective frobK := frobK.toRingHom.injective
  have hS_img_eq : S.image frobK = S :=
    Finset.eq_of_subset_of_card_le hS_img_sub
      (by rw [Finset.card_image_of_injective _ hfrob_inj])
  let P : (AlgebraicClosure K)[X] := ∏ r ∈ S, (X - C r)
  have hP_map : P.map frobK.toRingHom = P := by
    dsimp [P]
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    trans ∏ r ∈ S.image frobK, (X - C r)
    · exact (Finset.prod_image (f := fun r ↦ X - C r) (g := frobK)
        fun a _ b _ hab ↦ hfrob_inj hab).symm
    · rw [hS_img_eq]
  have hcoeff_range : ∀ k : ℕ, P.coeff k ∈ Set.range (algebraMap K (AlgebraicClosure K)) :=
    fun k ↦ by
      apply mem_range_algebraMap_of_pow_card_eq_self K
      have h1 : frobK (P.coeff k) = (P.map frobK.toRingHom).coeff k :=
        (Polynomial.coeff_map frobK.toRingHom k).symm
      rw [hP_map] at h1
      exact (hfrob_apply (P.coeff k)).symm.trans h1
  let Q : K[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial k (hcoeff_range k).choose
  have hQ_map : Q.map (algebraMap K (AlgebraicClosure K)) = P := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp [Q]
    change algebraMap K (AlgebraicClosure K)
        (Polynomial.lcoeff K k (∑ j ∈ Finset.range (P.natDegree + 1),
          Polynomial.monomial j (hcoeff_range j).choose)) = P.coeff k
    rw [map_sum (Polynomial.lcoeff K k)]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]
        exact (hcoeff_range k).choose_spec
      · intro j _ hjk
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hjk]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hk)).elim
    · have hzero : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, Finset.sum_eq_zero]
      · exact map_zero _
      · intro j hj
        have hj' : j < P.natDegree + 1 := Finset.mem_range.mp hj
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, show j ≠ k by omega]
  have hQ_aeval_x : Polynomial.aeval x Q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ_map]
    dsimp [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hmem_S x).mpr ⟨0, by simp⟩) (by simp)
  have hdvd : minpoly K x ∣ Q := minpoly.dvd K x hQ_aeval_x
  have hQ_aeval_y : Polynomial.aeval y Q = 0 := by
    have hy_min : Polynomial.aeval y (minpoly K x) = 0 := by
      rw [← (mem_galoisOrbit_iff_minpoly_eq K x y).mp hy]
      exact minpoly.aeval K y
    exact minpoly.dvd_iff.mp (dvd_trans (minpoly.dvd K y hy_min) hdvd)
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ_map] at hQ_aeval_y
  dsimp [P] at hQ_aeval_y
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hQ_aeval_y
  rcases hQ_aeval_y with ⟨r, hr_mem, hr_eq⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr_eq
  rw [← hmem_S y]
  exact hr_eq ▸ hr_mem

/-- Proposition 14.1: over a finite field $K = \mathbb{F}_q$ with
$\mathrm{char}(K) \nmid |G|$, the spectral algebra $\mathcal{A}_K(\mathrm{Cay}(G, S))$ is
semisimple and decomposes into finite field factors $K[X]/(\Psi_{\mathcal{O}, K}) \cong
\mathbb{F}_{q^d}$ ($d \ge 1$) corresponding to the Frobenius orbits $\{x^{q^m}\}$ of Cayley
eigenvalues. -/
theorem prop_finiteField_semisimple_frobenius (K : Type*) [Field K] [Fintype K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    IsSemisimpleRing (spectralAlgebra K (addCayley (S : Set G))) ∧
      Nonempty (spectralAlgebra K (addCayley (S : Set G)) ≃ₐ[K]
        ∀ 𝒪 : orbitPartition K G S, K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) ∧
      (∀ x ∈ cayleyEigenvalues K G S, ∀ y : AlgebraicClosure K,
        y ∈ galoisOrbit K x ↔ ∃ m : ℕ, y = x ^ (Fintype.card K ^ m)) ∧
      (∀ 𝒪 : orbitPartition K G S, 1 ≤ (orbitMinpoly K G S 𝒪.1).natDegree ∧
        ∀ [Fintype (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1})],
          Fintype.card (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) =
            Fintype.card K ^ (orbitMinpoly K G S 𝒪.1).natDegree) := by
  refine ⟨isSemisimpleRing_spectralAlgebra_addCayley K hS hchar,
    ⟨spectralAlgebraEquivPiOrbitQuotient K hS hchar⟩,
    fun x _ y ↦ galoisOrbit_eq_frobeniusOrbit_of_finiteField K x y, fun 𝒪 ↦ ⟨?_, ?_⟩⟩
  · rw [natDegree_orbitMinpoly_eq_card hchar 𝒪.2]
    exact Finset.Nonempty.card_pos (nonempty_of_mem_orbitPartition 𝒪.2)
  · intro _
    exact card_orbitQuotient_of_finiteField K 𝒪

end FiniteFieldFrobenius

/-! ### Section 17: Explicit Galois Stabilizer and Double Quotient (Proposition 17.1) -/

section GaloisStabilizer

private lemma orbitQuotientCyclotomicEmb_galoisCyclotomicToOrbitQuotient {G : Type*}
    [AddCommGroup G] [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) (a : (ZMod (Fintype.card G))ˣ)
    (x : ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) :
    orbitQuotientCyclotomicEmb hS 𝒪 (galoisCyclotomicToOrbitQuotient hS 𝒪 a x) =
      ((cyclotomicAutEquiv (Fintype.card G)).symm a) (orbitQuotientCyclotomicEmb hS 𝒪 x) := by
  let N := Fintype.card G
  let emb := orbitQuotientCyclotomicEmb hS 𝒪
  let σ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ := (cyclotomicAutEquiv N).symm a
  let eLE := emb.equivFieldRange
  have hemb_symm : ∀ z : emb.fieldRange, emb (eLE.symm z) = (z : CyclotomicField N ℚ) :=
    fun z ↦ congrArg Subtype.val (eLE.apply_symm_apply z)
  have hact_x : (restrictCyclotomicAut emb.fieldRange σ) (eLE x) =
      ⟨σ (emb x), cyclotomic_rat_intermediate_stable _ σ (eLE x).2⟩ := rfl
  change emb (eLE.symm ((restrictCyclotomicAut emb.fieldRange σ) (eLE x))) = σ (emb x)
  rw [hact_x, hemb_symm]

/-- Proposition 17.1: for any cyclotomic character $\chi$ whose
character sum $\lambda_\chi$ represents the generator $X$ of $L_{\mathcal{O}}$ under
`orbitQuotientCyclotomicEmb`, an element $a \in (\mathbb{Z}/|G|\mathbb{Z})^\times$ lies in the
kernel of the cyclotomic Galois homomorphism `galoisCyclotomicToOrbitQuotient hS 𝒪` if and only
if $\lambda_{\chi^a} = \lambda_\chi$. -/
theorem mem_ker_galoisCyclotomicToOrbitQuotient_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S)
    (χ : AddChar G (CyclotomicField (Fintype.card G) ℚ))
    (hχ : orbitQuotientCyclotomicEmb hS 𝒪
      (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X) = charSum S χ)
    (a : (ZMod (Fintype.card G))ˣ) :
    a ∈ MonoidHom.ker (galoisCyclotomicToOrbitQuotient hS 𝒪) ↔
      charSum S (χ ^ (a : ZMod (Fintype.card G)).val) = charSum S χ := by
  let N := Fintype.card G
  let emb := orbitQuotientCyclotomicEmb hS 𝒪
  let x₀ : ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1} :=
    Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X
  let σ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ := (cyclotomicAutEquiv N).symm a
  have hact : emb (galoisCyclotomicToOrbitQuotient hS 𝒪 a x₀) =
      charSum S (χ ^ (a : ZMod N).val) := by
    rw [orbitQuotientCyclotomicEmb_galoisCyclotomicToOrbitQuotient hS 𝒪 a x₀, hχ]
    have hgal := galois_action_charSum S σ χ
    change σ (charSum S χ) = charSum S (χ ^ (cyclotomicAutEquiv N σ : ZMod N).val) at hgal
    rwa [(cyclotomicAutEquiv N).apply_symm_apply a] at hgal
  have hfix : galoisCyclotomicToOrbitQuotient hS 𝒪 a = 1 ↔
      galoisCyclotomicToOrbitQuotient hS 𝒪 a x₀ = x₀ := by
    refine ⟨fun h ↦ by simp [h], fun hx0 ↦ ?_⟩
    ext y
    induction y using Submodule.Quotient.induction_on with
    | H f =>
      change galoisCyclotomicToOrbitQuotient hS 𝒪 a
          (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) f) =
        Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) f
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hx0,
          show Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) (C c) =
            algebraMap ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) c from rfl,
          AlgEquiv.commutes]
  rw [MonoidHom.mem_ker, hfix]
  exact ⟨fun h ↦ by rw [← hact, h, hχ], fun h ↦ emb.injective (hact.trans (h.trans hχ.symm))⟩

/-- Proposition 17.1: there exists a character $\chi \in \widehat{G}$
mapping $X \in L_{\mathcal{O}}$ to $\lambda_\chi$ such that the kernel of
`galoisCyclotomicToOrbitQuotient hS 𝒪` equals the stabilizer
$\{a \in (\mathbb{Z}/|G|\mathbb{Z})^\times : \lambda_{\chi^a} = \lambda_\chi\}$. -/
theorem exists_char_ker_eq_stabilizer {G : Type*} [AddCommGroup G] [Fintype G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    ∃ χ : AddChar G (CyclotomicField (Fintype.card G) ℚ),
      orbitQuotientCyclotomicEmb hS 𝒪
          (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X) = charSum S χ ∧
        (MonoidHom.ker (galoisCyclotomicToOrbitQuotient hS 𝒪) :
            Set (ZMod (Fintype.card G))ˣ) =
          {a : (ZMod (Fintype.card G))ˣ |
            charSum S (χ ^ (a : ZMod (Fintype.card G)).val) = charSum S χ} := by
  obtain ⟨χ, hχ⟩ := orbitQuotientAlgHomMaximalRealSubfield_mk_X_eq_charSum hS 𝒪
  have hχ' : orbitQuotientCyclotomicEmb hS 𝒪
      (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X) = charSum S χ := hχ
  exact ⟨χ, hχ', Set.ext fun a ↦ mem_ker_galoisCyclotomicToOrbitQuotient_iff hS 𝒪 χ hχ' a⟩

/-- Proposition 17.1: double-quotient isomorphism
$$\bigl[(\mathbb{Z}/|G|\mathbb{Z})^\times / \langle -1 \rangle\bigr] \big/
\bigl[\mathrm{Stab}(\lambda_{\mathcal{O}}) / \langle -1 \rangle\bigr] \;\simeq^*\;
\mathrm{Gal}(L_{\mathcal{O}} / \mathbb{Q}).$$ -/
noncomputable def galoisGroup_orbitQuotient_equiv_doubleQuotient {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) :
    (((ZMod (Fintype.card G))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (Fintype.card G))ˣ)) ⧸
        (MonoidHom.ker (galoisCyclotomicToOrbitQuotient hS 𝒪)).map
          (QuotientGroup.mk' (Subgroup.zpowers (-1 : (ZMod (Fintype.card G))ˣ)))) ≃*
      ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ]
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1})) :=
  (QuotientGroup.quotientQuotientEquivQuotient
    (Subgroup.zpowers (-1 : (ZMod (Fintype.card G))ˣ))
    (MonoidHom.ker (galoisCyclotomicToOrbitQuotient hS 𝒪))
    (zpowers_neg_one_le_ker_galoisCyclotomicToOrbitQuotient hS 𝒪)).trans
    (galoisGroup_orbitQuotient_equiv_quotient hS 𝒪)

end GaloisStabilizer

/-! ### Section 17: Example 17.2 — Maximal Real Cyclotomic Galois Groups -/

section MaximalRealGalois

private lemma complex_star_eq_inv_of_pow {d : ℕ} [NeZero d] {z : ℂ} (hz : z ^ d = 1) :
    star z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne d)).mp
      (by rw [← norm_pow, hz, norm_one])
  have hmul : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma card_units_zmod_quot_zpowers_neg_one (d : ℕ) [NeZero d] :
    Nat.card ((ZMod d)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d)ˣ)) =
      if d ≤ 2 then 1 else d.totient / 2 := by
  have hd_pos : 0 < d := NeZero.pos d
  have hmul : Nat.card (Subgroup.zpowers (-1 : (ZMod d)ˣ)) *
      Nat.card ((ZMod d)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d)ˣ)) = d.totient := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  split_ifs with hd2
  · have htot : d.totient = 1 := by
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> decide
    rw [htot] at hmul
    exact Nat.eq_one_of_dvd_one ⟨_, hmul.symm.trans (mul_comm _ _)⟩
  · have hneg1_ne : (-1 : (ZMod d)ˣ) ≠ 1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod d) = 0 := by
        have h' : (-1 : ZMod d) = 1 := congrArg Units.val h
        calc ((2 : ℕ) : ZMod d) = 1 + 1 := by norm_num
          _ = 1 + (-1) := by nth_rw 2 [← h']
          _ = 0 := add_neg_cancel 1
      have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h2
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hdvd
    have hord : orderOf (-1 : (ZMod d)ˣ) = 2 := by
      refine orderOf_eq_prime ?_ hneg1_ne
      simp
    rw [Nat.card_zpowers, hord] at hmul
    omega

private lemma finrank_maximalRealSubfield_cyclotomic_eq (d : ℕ) [NeZero d] :
    Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) =
      if d ≤ 2 then 1 else d.totient / 2 := by
  have hd_pos : 0 < d := NeZero.pos d
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
  have : FiniteDimensional ℚ (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.finiteDimensional {d} ℚ (CyclotomicField d ℚ)
  split_ifs with hd2
  · have htot : Module.finrank ℚ (CyclotomicField d ℚ) = 1 := by
      rw [IsCyclotomicExtension.finrank (CyclotomicField d ℚ)
        (Polynomial.cyclotomic.irreducible_rat hd_pos)]
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> decide
    have hdvd : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) ∣ 1 :=
      ⟨Module.finrank (NumberField.maximalRealSubfield (CyclotomicField d ℚ))
        (CyclotomicField d ℚ), by rw [Module.finrank_mul_finrank, htot]⟩
    exact Nat.eq_one_of_dvd_one hdvd
  · have hd3 : 3 ≤ Fintype.card (ZMod d) := by rw [ZMod.card]; omega
    have hfin := finrank_maximalRealSubfield_cyclotomicField (ZMod d) hd3
    rwa [ZMod.card] at hfin

/-- Example 17.2: for every $d \ge 1$, restriction of $\mathrm{Gal}(\mathbb{Q}(\zeta_d)/\mathbb{Q})
\simeq^* (\mathbb{Z}/d\mathbb{Z})^\times$ to the maximal real subfield $\mathbb{Q}(\zeta_d)^+$
induces a group isomorphism
$$(\mathbb{Z}/d\mathbb{Z})^\times / \langle -1 \rangle \;\simeq^*\;
\mathrm{Gal}(\mathbb{Q}(\zeta_d)^+ / \mathbb{Q}).$$ -/
noncomputable def galoisGroup_maximalRealSubfield_equiv (d : ℕ) [NeZero d] :
    ((ZMod d)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d)ˣ)) ≃*
      (NumberField.maximalRealSubfield (CyclotomicField d ℚ) ≃ₐ[ℚ]
        NumberField.maximalRealSubfield (CyclotomicField d ℚ)) := by
  classical
  let L := CyclotomicField d ℚ
  let Kplus := NumberField.maximalRealSubfield L
  let KplusField : IntermediateField ℚ L :=
    Kplus.toIntermediateField fun q ↦ by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem Kplus q
  have : IsCyclotomicExtension {d} ℚ L :=
    @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {d} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {d} ℚ L
  have : Normal ℚ L := IsGalois.to_normal
  have : Normal ℚ KplusField := IntermediateField.normal_iff_forall_map_le'.mpr fun σ z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map KplusField).mp hz
    exact cyclotomic_rat_intermediate_stable KplusField σ hy
  have : IsGalois ℚ KplusField := {}
  let ePlus : KplusField ≃ₐ[ℚ] Kplus :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun q ↦ Subtype.ext (by
        change algebraMap ℚ L q = (algebraMap ℚ Kplus q : L)
        simp [eq_ratCast]) }
  have : IsGalois ℚ Kplus := IsGalois.of_algEquiv ePlus
  have : Normal ℚ Kplus := IsGalois.to_normal
  have : FiniteDimensional ℚ Kplus :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom ℚ Kplus L).toLinearMap
      (IsScalarTower.toAlgHom ℚ Kplus L).injective
  let res : (ZMod d)ˣ →* (Kplus ≃ₐ[ℚ] Kplus) :=
    (AlgEquiv.restrictNormalHom Kplus).comp (cyclotomicAutEquiv d).symm.toMonoidHom
  have hres_surj : Function.Surjective res :=
    (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := Kplus) (E := L)).comp
      (cyclotomicAutEquiv d).symm.surjective
  have hneg1_ker : Subgroup.zpowers (-1 : (ZMod d)ˣ) ≤ MonoidHom.ker res := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    let σ : L ≃ₐ[ℚ] L := (cyclotomicAutEquiv d).symm (-1)
    let ζ : L := IsCyclotomicExtension.zeta d ℚ L
    have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ L
    have hσζ : σ ζ = ζ⁻¹ := by
      have hact := @IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one d inferInstance ℚ _ L
        _ _ _ _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)) σ ζ hζ.pow_eq_one
      have heq : @IsCyclotomicExtension.autEquivPow d inferInstance ℚ _ L _ _ _ _
          (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)) σ = (-1 : (ZMod d)ˣ) :=
        (cyclotomicAutEquiv d).apply_symm_apply (-1)
      change σ ζ = _ at hact
      rw [hact, heq]
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ d).mp
        (show ((((-1 : (ZMod d)ˣ) : ZMod d).val + 1 : ℕ) : ZMod d) = 0 by push_cast; simp)
      exact (inv_eq_of_mul_eq_one_left (by
        rw [← pow_succ, hm, pow_mul, hζ.pow_eq_one, one_pow])).symm
    have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
    let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let g₁ : L →ₐ[ℚ] ℂ := φ.comp σ.toAlgHom
    let g₂ : L →ₐ[ℚ] ℂ :=
      { toRingHom := (starRingEnd ℂ).comp φ.toRingHom
        commutes' := fun q ↦ by simp [eq_ratCast] }
    have hg_eq : g₁ = g₂ := by
      refine AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
        fun x hx ↦ ?_
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (σ ζ) = star (φ ζ)
      rw [hσζ, map_inv₀]
      exact (complex_star_eq_inv_of_pow (by rw [← map_pow, hζ.pow_eq_one, map_one])).symm
    have hσ_fix : ∀ x ∈ Kplus, σ x = x := fun x hx ↦ by
      have hφx : φ (σ x) = φ x := by
        have h1 := AlgHom.congr_fun hg_eq x
        change φ (σ x) = star (φ x) at h1
        rw [h1]
        exact (NumberField.mem_maximalRealSubfield_iff x).mp hx φ.toRingHom
      exact φ.injective hφx
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    change algebraMap Kplus L (σ.restrictNormal Kplus x) = algebraMap Kplus L x
    rw [AlgEquiv.restrictNormal_commutes]
    exact hσ_fix x.1 x.2
  let resQuot : ((ZMod d)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d)ˣ)) →* (Kplus ≃ₐ[ℚ] Kplus) :=
    QuotientGroup.lift (Subgroup.zpowers (-1 : (ZMod d)ˣ)) res hneg1_ker
  have hresQuot_surj : Function.Surjective resQuot := fun y ↦ by
    obtain ⟨a, rfl⟩ := hres_surj y
    exact ⟨QuotientGroup.mk a, rfl⟩
  have hcard_eq : Nat.card ((ZMod d)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d)ˣ)) =
      Nat.card (Kplus ≃ₐ[ℚ] Kplus) := by
    rw [card_units_zmod_quot_zpowers_neg_one d, IsGalois.card_aut_eq_finrank,
      finrank_maximalRealSubfield_cyclotomic_eq d]
  have : Finite (Kplus ≃ₐ[ℚ] Kplus) := Finite.of_surjective res hres_surj
  let _ := Fintype.ofFinite (Kplus ≃ₐ[ℚ] Kplus)
  exact MulEquiv.ofBijective resQuot
    ((Fintype.bijective_iff_surjective_and_card resQuot).mpr ⟨hresQuot_surj, by
      simpa [Nat.card_eq_fintype_card] using hcard_eq⟩)

/-- Example 17.2 (odd prime case): for any odd prime $p \ge 3$, both
$(\mathbb{Z}/p\mathbb{Z})^\times / \langle -1 \rangle$ and
$\mathrm{Gal}(\mathbb{Q}(\zeta_p)^+ / \mathbb{Q})$ are cyclic groups of order $(p - 1)/2$. -/
theorem example_galoisGroup_odd_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    IsCyclic ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) ∧
      Nat.card ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) = (p - 1) / 2 ∧
      IsCyclic (NumberField.maximalRealSubfield (CyclotomicField p ℚ) ≃ₐ[ℚ]
        NumberField.maximalRealSubfield (CyclotomicField p ℚ)) ∧
      Nat.card (NumberField.maximalRealSubfield (CyclotomicField p ℚ) ≃ₐ[ℚ]
        NumberField.maximalRealSubfield (CyclotomicField p ℚ)) = (p - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcyc_units : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  have hcyc_quot : IsCyclic ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) :=
    isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have hcard_quot : Nat.card ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) = (p - 1) / 2 := by
    rw [card_units_zmod_quot_zpowers_neg_one p, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      Nat.totient_prime hp]
  let e := galoisGroup_maximalRealSubfield_equiv p
  exact ⟨hcyc_quot, hcard_quot, e.isCyclic.mp hcyc_quot,
    (Nat.card_congr e.toEquiv).symm.trans hcard_quot⟩

end MaximalRealGalois

end Papers.arxiv_2609_09222
