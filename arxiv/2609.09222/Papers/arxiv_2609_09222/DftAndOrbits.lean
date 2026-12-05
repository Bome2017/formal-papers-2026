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

public import Papers.arxiv_2609_09222.Defs
public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import PaperLib.Combinatorics.SimpleGraph.FactorCritical
import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import Mathlib.Algebra.DirectSum.AddChar
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.CMField

/-!
# Abelian DFT Diagonalization, Cyclotomic Containment, and Galois Orbits

This module formalizes Sections 2 (connectedness characterization), 4 (abelian discrete Fourier
transform diagonalization and cyclotomic containment), and 5 (Galois action on character sums,
orbit partition, and pairwise coprimality of orbit minimal polynomials) of `arXiv:2609.09222`:

1. **Connectedness of additive Cayley graphs** (`connected_addCayley_iff_closure_eq_top`):
   for a symmetric connection set $S \subseteq G$ in an additive abelian group,
   $\mathrm{Cay}(G, S)$ is connected if and only if $S$ generates $G$.
2. **Abelian DFT diagonalization and squarefree minimal polynomial**
   (`addChar_apply_pow_card_eq_one`, `card_addChar_algClosure_eq`,
   `sum_addChar_eq_ite`, `dftMatrix`, `dftMatrixInv`, `dftMatrix_mul_dftMatrixInv`,
   `dftMatrixInv_mul_dftMatrix`, `dft_diagonalize`, `squarefree_minpoly_adjMatrix_addCayley`):
   over a field $K$ with $\mathrm{char}(K) \nmid |G|$, constructs the discrete Fourier transform
   matrix $F = (\chi(g))_{g, \chi} \in M_{G \times \widehat{G}}(\overline{K})$, proves
   $F^{-1} = |G|^{-1}(\chi(-g))_{\chi, g}$, establishes the diagonalization
   $F^{-1} A F = \mathrm{diag}(\lambda_\chi)_\chi$, and deduces that $m_{G, S, K} \in K[X]$ is
   squarefree.
3. **Cyclotomic and real containment** (`charSum_mem_maximalRealSubfield`,
   `finrank_adjoin_charSum_dvd`, `finrank_maximalRealSubfield_cyclotomicField`,
   `complex_charSum_mem_cyclotomicIntermediateField`, `complex_charSum_im_eq_zero`):
   proves that every character sum $\lambda_\chi$ for a symmetric connection set lies in the
   maximal real subfield $\mathbb{Q}(\zeta_N)^+$ of $\mathbb{Q}(\zeta_N)$ (with
   $[\mathbb{Q}(\lambda_\chi) : \mathbb{Q}] \mid [\mathbb{Q}(\zeta_N)^+ : \mathbb{Q}] =
   \varphi(N)/2$ for $N \ge 3$) and in the real part of `Complex.cyclotomicIntermediateField N`.
4. **Galois orbits and coprime orbit minimal polynomials** (`galois_action_charSum`,
   `cayleyEigenvalues`, `galoisOrbit`, `orbitPartition`, `orbitMinpoly`,
   `isCoprime_orbitMinpoly`): establishes $\sigma_a(\lambda_\chi) = \lambda_{\chi^a}$ under
   $\mathrm{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q}) \simeq (\mathbb{Z}/N\mathbb{Z})^\times$,
   partitions the Cayley eigenvalues in $\overline{K}$ into $\mathrm{Gal}(\overline{K}/K)$-orbits
   $\mathcal{O}_K(G, S)$, and proves that the associated monic minimal polynomials
   $\Psi_{\mathcal{O}, K} \in K[X]$ are irreducible of degree $|\mathcal{O}|$ and pairwise
   coprime.

## Main declarations

- `Papers.arxiv_2609_09222.connected_addCayley_iff_closure_eq_top`.
- `Papers.arxiv_2609_09222.addChar_apply_pow_card_eq_one`,
  `Papers.arxiv_2609_09222.card_addChar_algClosure_eq`,
  `Papers.arxiv_2609_09222.sum_addChar_eq_ite`,
  `Papers.arxiv_2609_09222.dftMatrix`, `Papers.arxiv_2609_09222.dftMatrixInv`,
  `Papers.arxiv_2609_09222.dftMatrix_mul_dftMatrixInv`,
  `Papers.arxiv_2609_09222.dftMatrixInv_mul_dftMatrix`,
  `Papers.arxiv_2609_09222.dft_diagonalize`,
  `Papers.arxiv_2609_09222.squarefree_minpoly_adjMatrix_addCayley`.
- `Papers.arxiv_2609_09222.charSum_mem_maximalRealSubfield`,
  `Papers.arxiv_2609_09222.finrank_adjoin_charSum_dvd`,
  `Papers.arxiv_2609_09222.finrank_maximalRealSubfield_cyclotomicField`,
  `Papers.arxiv_2609_09222.complex_charSum_mem_cyclotomicIntermediateField`,
  `Papers.arxiv_2609_09222.complex_charSum_im_eq_zero`.
- `Papers.arxiv_2609_09222.galois_action_charSum`,
  `Papers.arxiv_2609_09222.cayleyEigenvalues`,
  `Papers.arxiv_2609_09222.galoisOrbit`,
  `Papers.arxiv_2609_09222.orbitPartition`,
  `Papers.arxiv_2609_09222.orbitMinpoly`,
  `Papers.arxiv_2609_09222.isCoprime_orbitMinpoly`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections 2, 4,
5):
- Section 2: `connected_addCayley_iff_closure_eq_top`.
- Theorem 4.1: `addChar_apply_pow_card_eq_one`,
  `card_addChar_algClosure_eq`,
  `sum_addChar_eq_ite`, `dftMatrix`, `dftMatrixInv`, `dftMatrix_mul_dftMatrixInv`,
  `dftMatrixInv_mul_dftMatrix`, `dft_diagonalize`, `squarefree_minpoly_adjMatrix_addCayley`.
- Corollary 4.2: `charSum_mem_maximalRealSubfield`,
  `finrank_adjoin_charSum_dvd`, `finrank_maximalRealSubfield_cyclotomicField`,
  `complex_charSum_mem_cyclotomicIntermediateField`, `complex_charSum_im_eq_zero`.
- Lemma 5.1: `galois_action_charSum`.
- Definition 5.3: `cayleyEigenvalues`, `galoisOrbit`, `orbitPartition`,
  `orbitMinpoly`.
- Lemma 5.4: `isCoprime_orbitMinpoly`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial Pointwise DirectSum
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 2: Connectedness Characterization of Additive Cayley Graphs -/

section Connectedness

private lemma sub_mem_closure_of_addCayley_walk {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsSymmetricConnectionSet S) {u v : G} (p : (addCayley S).Walk u v) :
    v - u ∈ AddSubgroup.closure S := by
  induction p with
  | nil =>
    rw [sub_self]
    exact zero_mem _
  | @cons a b c hadj _ ih =>
    have hba : b - a ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure ((addCayley_adj_iff_sub_mem hS a b).mp hadj)
    have hca : c - a = (c - b) + (b - a) := (sub_add_sub_cancel c b a).symm
    rw [hca]
    exact add_mem ih hba

/-- Section 2: for a symmetric connection set $S$ of an additive abelian
group $G$, the Cayley graph `SimpleGraph.addCayley S` is connected if and only if $S$ generates
$G$. -/
theorem connected_addCayley_iff_closure_eq_top {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsSymmetricConnectionSet S) :
    (addCayley S).Connected ↔ AddSubgroup.closure S = ⊤ := by
  refine ⟨fun hconn ↦ eq_top_iff.mpr fun g _ ↦ ?_, addCayley_connected_of_closure_eq_top⟩
  obtain ⟨p⟩ := hconn 0 g
  simpa using sub_mem_closure_of_addCayley_walk hS p

end Connectedness

/-! ### Section 4.1: Character Orthogonality and Abelian DFT Diagonalization -/

section DftDiagonalization

/-- On a finite additive abelian group $G$, every character value $\chi(g)$ is a $|G|$-th root of
unity. -/
theorem addChar_apply_pow_card_eq_one {G M : Type*} [AddCommGroup G] [Fintype G]
    [CommMonoid M] (χ : AddChar G M) (g : G) :
    χ g ^ Fintype.card G = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- Scoped `Fintype` instance on `AddChar G (AlgebraicClosure K)` for a finite additive abelian
group `G`, obtained by embedding characters into $|G|$-th roots of unity on `G`. -/
noncomputable scoped instance instFintypeAddCharAlgClosure (K G : Type*) [Field K]
    [AddCommGroup G] [Fintype G] :
    Fintype (AddChar G (AlgebraicClosure K)) := by
  classical
  let P : (AlgebraicClosure K)[X] := X ^ Fintype.card G - 1
  have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero Fintype.card_pos 1
  let instRoots : Fintype {ζ : AlgebraicClosure K // ζ ^ Fintype.card G = 1} :=
    Fintype.ofEquiv {ζ : AlgebraicClosure K // ζ ∈ P.roots.toFinset}
      (Equiv.subtypeEquivRight fun ζ ↦ by simp [P, mem_roots hP_ne, sub_eq_zero]).symm
  let instPi : Fintype (G → {ζ : AlgebraicClosure K // ζ ^ Fintype.card G = 1}) :=
    @Pi.instFintype G _ _ _ (fun _ ↦ instRoots)
  exact @Fintype.ofInjective (AddChar G (AlgebraicClosure K))
    (G → {ζ : AlgebraicClosure K // ζ ^ Fintype.card G = 1}) instPi
    (fun χ g ↦ ⟨χ g, addChar_apply_pow_card_eq_one χ g⟩)
    (fun _ _ h ↦ DFunLike.ext _ _ fun g ↦ congrArg Subtype.val (congrFun h g))

private lemma natCast_ne_zero_of_not_ringChar_dvd {K : Type*} [Field K] {d : ℕ}
    (hd : ¬ (ringChar K ∣ d)) :
    (d : AlgebraicClosure K) ≠ 0 := by
  have hdK : (d : K) ≠ 0 := fun h ↦ hd ((CharP.cast_eq_zero_iff K (ringChar K) d).mp h)
  have hcast : (d : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) (d : K) :=
    (map_natCast (algebraMap K (AlgebraicClosure K)) d).symm
  rw [hcast]
  exact fun h ↦ hdK ((RingHom.injective (algebraMap K (AlgebraicClosure K)))
    (h.trans (map_zero _).symm))

private lemma neZero_of_not_ringChar_dvd {K : Type*} [Field K] {d : ℕ}
    (hd : ¬ (ringChar K ∣ d)) :
    d ≠ 0 := by
  rintro rfl
  exact hd (dvd_zero _)

private noncomputable def zmodAddCharEquivRoots (K : Type*) [Field K] {d : ℕ}
    (hd : ¬ (ringChar K ∣ d)) :
    AddChar (ZMod d) (AlgebraicClosure K) ≃ {ζ : AlgebraicClosure K // ζ ^ d = 1} := by
  have hd_ne : d ≠ 0 := neZero_of_not_ringChar_dvd hd
  have : NeZero d := ⟨hd_ne⟩
  refine
    { toFun := fun χ ↦ ⟨χ 1, by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
          AddChar.map_zero_eq_one]⟩
      invFun := fun ζ ↦
        { toFun := fun x ↦ ζ.1 ^ x.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun x y ↦ by
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ d) ζ.2, pow_add] }
      left_inv := fun χ ↦ by
        ext x
        dsimp only
        calc
          χ 1 ^ x.val = χ (x.val • (1 : ZMod d)) := (AddChar.map_nsmul_eq_pow χ x.val 1).symm
          _ = χ x := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_val, ZMod.cast_id', id_eq]
      right_inv := fun ζ ↦ by
        ext
        dsimp only
        rcases eq_or_ne d 1 with rfl | hd1
        · have hζ1 : ζ.1 = 1 := by simpa using ζ.2
          simp [hζ1]
        · have : Fact (1 < d) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hd_ne, hd1⟩⟩
          change ζ.1 ^ (1 : ZMod d).val = ζ.1
          rw [ZMod.val_one, pow_one] }

private lemma card_addChar_zmod_algClosure_eq (K : Type*) [Field K] {d : ℕ}
    (hd : ¬ (ringChar K ∣ d))
    (instChars : Fintype (AddChar (ZMod d) (AlgebraicClosure K))) :
    @Fintype.card (AddChar (ZMod d) (AlgebraicClosure K)) instChars = d := by
  classical
  have hd_ne : d ≠ 0 := neZero_of_not_ringChar_dvd hd
  have hdL : (d : AlgebraicClosure K) ≠ 0 := natCast_ne_zero_of_not_ringChar_dvd hd
  have : NeZero d := ⟨hd_ne⟩
  let P : (AlgebraicClosure K)[X] := X ^ d - 1
  have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hd_ne) 1
  let instRoots : Fintype {ζ : AlgebraicClosure K // ζ ^ d = 1} :=
    Fintype.ofEquiv {ζ : AlgebraicClosure K // ζ ∈ P.roots.toFinset}
      (Equiv.subtypeEquivRight fun ζ ↦ by simp [P, mem_roots hP_ne, sub_eq_zero]).symm
  rw [@Fintype.card_congr _ _ instChars instRoots (zmodAddCharEquivRoots K hd)]
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_sep : P.Separable := by
    simpa [P] using Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure K) hdL one_ne_zero
  have hP_deg : P.natDegree = d := natDegree_X_pow_sub_C (1 : AlgebraicClosure K)
  have hroots_card : P.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hP_sep),
      splits_iff_card_roots.mp hP_splits, hP_deg]
  have hequiv :
      {ζ : AlgebraicClosure K // ζ ^ d = 1} ≃ {ζ : AlgebraicClosure K // ζ ∈ P.roots.toFinset} :=
    Equiv.subtypeEquivRight fun ζ ↦ by
      simp [P, mem_roots hP_ne, sub_eq_zero]
  rw [@Fintype.card_congr _ _ instRoots _ hequiv, Fintype.card_coe, hroots_card]

private def addCharCompEquiv {A B M : Type*} [AddCommGroup A] [AddCommGroup B] [CommMonoid M]
    (e : A ≃+ B) :
    AddChar B M ≃ AddChar A M where
  toFun ψ := ψ.compAddMonoidHom e.toAddMonoidHom
  invFun φ := φ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv ψ := by
    ext x
    simp
  right_inv φ := by
    ext x
    simp

private noncomputable def addCharDirectSumEquiv {ι R : Type*} {G : ι → Type*}
    [DecidableEq ι] [∀ i, AddCommGroup (G i)] [CommMonoid R] :
    (∀ i, AddChar (G i) R) ≃ AddChar (⨁ i, G i) R :=
  Equiv.ofBijective AddChar.directSum
    ⟨AddChar.directSum_injective, fun ψ ↦ by
      refine ⟨fun i ↦ ψ.compAddMonoidHom (DirectSum.of G i), ?_⟩
      ext x
      induction x using DirectSum.induction_on with
      | zero =>
        rw [AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
      | of i g =>
        simp only [AddChar.directSum, AddChar.toAddMonoidHomEquiv_symm_apply,
          DirectSum.toAddMonoid_of]
        rfl
      | add x y ihx ihy =>
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ihx, ihy]⟩

/-- When $\mathrm{char}(K) \nmid |G|$, the character group
$\widehat{G} = \mathrm{AddChar}\ G\ \overline{K}$ has cardinality $|G|$. -/
theorem card_addChar_algClosure_eq (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    Fintype.card (AddChar G (AlgebraicClosure K)) = Fintype.card G := by
  classical
  obtain ⟨ι, hιF, n, hn1, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let instFintypeIota : Fintype ι := hιF
  have instNeZeroNi : ∀ i : ι, NeZero (n i) := fun i ↦
    ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn1 i))⟩
  let ePi : G ≃ ∀ i, ZMod (n i) := e.toEquiv.trans DFinsupp.equivFunOnFintype
  have hcardG : Fintype.card G = ∏ i : ι, n i := by
    rw [Fintype.card_congr ePi, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (n i)
  have hchar_i : ∀ i : ι, ¬ (ringChar K ∣ n i) := fun i hdvd ↦
    hchar (hcardG ▸ dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  let instCharsDS : Fintype (AddChar (⨁ i, ZMod (n i)) (AlgebraicClosure K)) :=
    Fintype.ofEquiv _ (addCharCompEquiv e).symm
  let instChars : ∀ i : ι, Fintype (AddChar (ZMod (n i)) (AlgebraicClosure K)) :=
    fun i ↦ @instFintypeAddCharAlgClosure K (ZMod (n i)) _ _ (@ZMod.fintype (n i) _)
  let instCharsPi : Fintype (∀ i, AddChar (ZMod (n i)) (AlgebraicClosure K)) :=
    @Pi.instFintype ι _ _ instFintypeIota instChars
  rw [← @Fintype.card_congr _ _ instCharsDS _ (addCharCompEquiv e),
    ← @Fintype.card_congr _ _ instCharsPi instCharsDS addCharDirectSumEquiv,
    @Fintype.card_congr _ _ instCharsPi _ (Equiv.refl _), Fintype.card_pi, hcardG]
  exact Finset.prod_congr rfl fun i _ ↦ card_addChar_zmod_algClosure_eq K (hchar_i i) (instChars i)

private lemma doubleDualEmb_eq_zero_iff (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) (g : G) :
    (AddChar.doubleDualEmb g : AddChar (AddChar G (AlgebraicClosure K)) (AlgebraicClosure K)) = 0 ↔
      g = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ hg ▸ map_zero _⟩
  classical
  obtain ⟨ι, hιF, n, hn1, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let instFintypeIota : Fintype ι := hιF
  have instNeZeroNi : ∀ i : ι, NeZero (n i) := fun i ↦
    ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn1 i))⟩
  let ePi : G ≃ ∀ i, ZMod (n i) := e.toEquiv.trans DFinsupp.equivFunOnFintype
  have hcardG : Fintype.card G = ∏ i : ι, n i := by
    rw [Fintype.card_congr ePi, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (n i)
  by_contra hg_ne
  have heg_ne : e g ≠ 0 := fun h ↦ hg_ne (e.injective (h.trans (map_zero e).symm))
  have hex_i : ∃ i : ι, (e g) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact heg_ne (DFinsupp.ext hall)
  obtain ⟨i, hi_ne⟩ := hex_i
  have hchar_i : ¬ (ringChar K ∣ n i) := fun hdvd ↦
    hchar (hcardG ▸ dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have hniL : (n i : AlgebraicClosure K) ≠ 0 := natCast_ne_zero_of_not_ringChar_dvd hchar_i
  have : NeZero (n i : AlgebraicClosure K) := ⟨hniL⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_isPrimitiveRoot (AlgebraicClosure K) (n i)
  let φ : AddChar (ZMod (n i)) (AlgebraicClosure K) :=
    (zmodAddCharEquivRoots K hchar_i).symm ⟨ζ, hζ.pow_eq_one⟩
  let ψ : AddChar G (AlgebraicClosure K) :=
    (AddChar.directSum fun j ↦ if h : j = i then h ▸ φ else 0).compAddMonoidHom e.toAddMonoidHom
  have hψg : ψ g = ζ ^ ((e g) i).val := by
    have hds :
        ∀ v : ⨁ j, ZMod (n j),
          AddChar.directSum (fun j ↦ if h : j = i then h ▸ φ else 0) v = φ (v i) := by
      intro v
      induction v using DirectSum.induction_on with
      | zero =>
        rw [AddChar.map_zero_eq_one, DFinsupp.zero_apply, AddChar.map_zero_eq_one]
      | of j x =>
        by_cases hji : j = i
        · subst hji
          simp only [AddChar.directSum, AddChar.toAddMonoidHomEquiv_symm_apply,
            DirectSum.toAddMonoid_of, ↓reduceDIte, DirectSum.of_eq_same]
          rfl
        · rw [AddChar.directSum, AddChar.toAddMonoidHomEquiv_symm_apply,
            DirectSum.toAddMonoid_of, dite_eq_right_iff.mpr fun h ↦ (hji h).elim]
          have hzero : DirectSum.of (fun j ↦ ZMod (n j)) j x i = 0 :=
            DFinsupp.single_eq_of_ne (Ne.symm hji)
          rw [hzero, AddChar.map_zero_eq_one]
          rfl
      | add x y ihx ihy =>
        rw [AddChar.map_add_eq_mul, ihx, ihy, DFinsupp.add_apply, AddChar.map_add_eq_mul]
    change AddChar.directSum (fun j ↦ if h : j = i then h ▸ φ else 0) (e g) = _
    rw [hds (e g)]
    rfl
  have hval_ne : ((e g) i).val ≠ 0 := Nat.ne_of_gt (ZMod.val_pos.mpr hi_ne)
  have hval_lt : ((e g) i).val < n i := ZMod.val_lt ((e g) i)
  have hne1 : ψ g ≠ 1 := by
    rw [hψg]
    exact hζ.pow_ne_one_of_pos_of_lt hval_ne hval_lt
  have heq1 : ψ g = 1 := by
    have := DFunLike.congr_fun h0 ψ
    simpa using this
  exact hne1 heq1

/-- Column orthogonality of characters over $\overline{K}$ when $\mathrm{char}(K) \nmid |G|$:
$\sum_{\chi \in \widehat{G}} \chi(g) = |G|$ if $g = 0$ and $0$ otherwise. -/
theorem sum_addChar_eq_ite (K : Type*) [Field K] {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) (g : G) :
    ∑ ψ : AddChar G (AlgebraicClosure K), ψ g =
      if g = 0 then (Fintype.card G : AlgebraicClosure K) else 0 := by
  classical
  let dd : AddChar (AddChar G (AlgebraicClosure K)) (AlgebraicClosure K) :=
    AddChar.doubleDualEmb g
  change ∑ ψ : AddChar G (AlgebraicClosure K), dd ψ = _
  rw [@AddChar.sum_eq_ite _ _ _ _ _ _ dd (Classical.decEq _ dd 0),
    card_addChar_algClosure_eq K G hchar]
  by_cases hg : g = 0
  · have hdd : dd = 0 := (doubleDualEmb_eq_zero_iff K hchar g).mpr hg
    rw [ite_eq_left_iff.mpr fun h ↦ (h hdd).elim, ite_eq_left_iff.mpr fun h ↦ (h hg).elim]
  · have hdd : dd ≠ 0 := fun h ↦ hg ((doubleDualEmb_eq_zero_iff K hchar g).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hdd h).elim, ite_eq_right_iff.mpr fun h ↦ (hg h).elim]

/-- The discrete Fourier transform matrix $F = (\chi(g))_{g \in G, \chi \in \widehat{G}}$ over
$\overline{K}$. -/
def dftMatrix (K G : Type*) [Field K] [AddCommGroup G] :
    Matrix G (AddChar G (AlgebraicClosure K)) (AlgebraicClosure K) :=
  Matrix.of fun g ψ ↦ ψ g

/-- Definitional unfolding of `dftMatrix`. -/
lemma dftMatrix_def (K G : Type*) [Field K] [AddCommGroup G] :
    dftMatrix K G = Matrix.of fun g ψ ↦ ψ g :=
  rfl

/-- Entry evaluation of `dftMatrix`. -/
@[simp]
lemma dftMatrix_apply (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    (g : G) (ψ : AddChar G (AlgebraicClosure K)) :
    dftMatrix K G g ψ = ψ g :=
  rfl

/-- The inverse discrete Fourier transform matrix
$F^{-1} = |G|^{-1} (\chi(-g))_{\chi \in \widehat{G}, g \in G}$ over $\overline{K}$. -/
noncomputable def dftMatrixInv (K G : Type*) [Field K] [AddCommGroup G] [Fintype G] :
    Matrix (AddChar G (AlgebraicClosure K)) G (AlgebraicClosure K) :=
  (Fintype.card G : AlgebraicClosure K)⁻¹ • Matrix.of fun ψ g ↦ ψ (-g)

/-- Definitional unfolding of `dftMatrixInv`. -/
lemma dftMatrixInv_def (K G : Type*) [Field K] [AddCommGroup G] [Fintype G] :
    dftMatrixInv K G =
      (Fintype.card G : AlgebraicClosure K)⁻¹ • Matrix.of fun ψ g ↦ ψ (-g) :=
  rfl

/-- Entry evaluation of `dftMatrixInv`. -/
@[simp]
lemma dftMatrixInv_apply (K : Type*) [Field K] {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : AddChar G (AlgebraicClosure K)) (g : G) :
    dftMatrixInv K G ψ g = (Fintype.card G : AlgebraicClosure K)⁻¹ * ψ (-g) :=
  rfl

/-- Right invertibility of the abelian DFT matrix: $F F^{-1} = I_G$. -/
theorem dftMatrix_mul_dftMatrixInv (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    dftMatrix K G * dftMatrixInv K G = 1 := by
  have hN : (Fintype.card G : AlgebraicClosure K) ≠ 0 := natCast_ne_zero_of_not_ringChar_dvd hchar
  ext g h
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm :
      ∀ ψ : AddChar G (AlgebraicClosure K),
        dftMatrix K G g ψ * dftMatrixInv K G ψ h =
          (Fintype.card G : AlgebraicClosure K)⁻¹ * ψ (g - h) := by
    intro ψ
    rw [dftMatrix_apply, dftMatrixInv_apply, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_addChar_eq_ite K hchar (g - h)]
  by_cases hgh : g = h
  · have hsub : g - h = 0 := sub_eq_zero.mpr hgh
    rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, ite_eq_left_iff.mpr fun h ↦ (h hgh).elim]
    exact inv_mul_cancel₀ hN
  · have hsub : g - h ≠ 0 := sub_ne_zero.mpr hgh
    rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, ite_eq_right_iff.mpr fun h ↦ (hgh h).elim]
    exact mul_zero _

/-- Left invertibility of the abelian DFT matrix: $F^{-1} F = I_{\widehat{G}}$. -/
theorem dftMatrixInv_mul_dftMatrix (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    dftMatrixInv K G * dftMatrix K G = 1 := by
  classical
  have hN : (Fintype.card G : AlgebraicClosure K) ≠ 0 := natCast_ne_zero_of_not_ringChar_dvd hchar
  ext ψ₁ ψ₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [dftMatrixInv_apply, dftMatrix_apply, mul_assoc, ← Finset.mul_sum,
    mul_comm (ψ₁ (-_)) (ψ₂ _), ← AddChar.sub_apply]
  rw [AddChar.sum_eq_ite (ψ₂ - ψ₁)]
  by_cases hψ : ψ₁ = ψ₂
  · have hsub : ψ₂ - ψ₁ = 0 := sub_eq_zero.mpr hψ.symm
    rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, ite_eq_left_iff.mpr fun h ↦ (h hψ).elim]
    exact inv_mul_cancel₀ hN
  · have hsub : ψ₂ - ψ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hψ)
    rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, ite_eq_right_iff.mpr fun h ↦ (hψ h).elim]
    exact mul_zero _

private lemma adjMatrix_addCayley_mul_dftMatrix (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] :
    (addCayley (S : Set G)).adjMatrix (AlgebraicClosure K) * dftMatrix K G =
      dftMatrix K G * Matrix.diagonal (fun ψ ↦ charSum S ψ) := by
  classical
  ext g ψ
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp_rw [dftMatrix_apply, adjMatrix_addCayley_apply hS, Finset.mem_coe, boole_mul]
  rw [Fintype.sum_equiv (Equiv.subRight g)
    (fun h ↦ if h - g ∈ S then ψ h else 0)
    (fun s ↦ if s ∈ S then ψ (s + g) else 0)
    (fun h ↦ by simp [Equiv.subRight_apply])]
  have hsum_eq :
      (∑ s : G, if s ∈ S then ψ (s + g) else 0) = ∑ s ∈ S, ψ (s + g) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun s _ hs ↦ ite_eq_right_iff.mpr fun h ↦
      (hs h).elim)]
    exact Finset.sum_congr rfl fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  rw [hsum_eq]
  simp_rw [AddChar.map_add_eq_mul, mul_comm _ (ψ g)]
  rw [← Finset.mul_sum, charSum_def]

/-- Theorem 4.1: for any finite abelian group $G$,
symmetric connection set $S \subseteq G$, and field $K$ with $\mathrm{char}(K) \nmid |G|$,
the DFT matrix $F$ diagonalizes the adjacency matrix $A$ of $\mathrm{Cay}(G, S)$ over
$\overline{K}$:
$$F^{-1} A F = \mathrm{diag}(\lambda_\chi)_{\chi \in \widehat{G}}.$$ -/
theorem dft_diagonalize (K : Type*) [Field K] {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    dftMatrixInv K G * (addCayley (S : Set G)).adjMatrix (AlgebraicClosure K) * dftMatrix K G =
      Matrix.diagonal (fun ψ ↦ charSum S ψ) := by
  rw [Matrix.mul_assoc, adjMatrix_addCayley_mul_dftMatrix K hS, ← Matrix.mul_assoc,
    dftMatrixInv_mul_dftMatrix K G hchar, Matrix.one_mul]

private lemma adjMatrix_algClosure_eq_map (K : Type*) [Field K] {V : Type*}
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Γ.adjMatrix (AlgebraicClosure K) = (Γ.adjMatrix K).map (algebraMap K (AlgebraicClosure K)) := by
  ext u v
  simp [adjMatrix_apply]

private lemma matrix_map_pow {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
    (i : K →+* L) (A : Matrix n n K) (k : ℕ) :
    (A.map i) ^ k = (A ^ k).map i := by
  induction k with
  | zero =>
    ext u v
    by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext u v
    simp [Matrix.mul_apply, map_sum, map_mul]

private lemma aeval_matrix_map {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
    (i : K →+* L) (A : Matrix n n K) (p : K[X]) :
    Polynomial.aeval (A.map i) (p.map i) = (Polynomial.aeval A p).map i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, ihp, ihq]
    ext u v
    simp
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrix_map_pow]
    ext u v
    by_cases huv : u = v <;> simp [huv]

private lemma aeval_conj_matrix {L m n : Type*} [Field L] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m n L) (Finv : Matrix n m L)
    (hFF : F * Finv = 1) (hFF' : Finv * F = 1) (D : Matrix n n L) (p : L[X]) :
    Polynomial.aeval (F * D * Finv) p = F * Polynomial.aeval D p * Finv := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, map_add, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, hFF]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        (F * D ^ k * Finv) * (F * D * Finv) = F * D ^ k * (Finv * F) * D * Finv := by
          simp only [Matrix.mul_assoc]
        _ = F * (D ^ k * D) * Finv := by
          rw [hFF', Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma aeval_diagonal_apply {L n : Type*} [Field L] [Fintype n] [DecidableEq n]
    (d : n → L) (p : L[X]) :
    Polynomial.aeval (Matrix.diagonal d) p =
      Matrix.diagonal (fun i ↦ Polynomial.aeval (d i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k c =>
    simp only [Polynomial.aeval_def, Polynomial.eval₂_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.diagonal_pow]
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-- Theorem 4.1 (squarefreeness): when $\mathrm{char}(K) \nmid |G|$, the minimal polynomial
$m_{G, S, K} \in K[X]$ of the adjacency matrix of $\mathrm{Cay}(G, S)$ over $K$ is squarefree. -/
theorem squarefree_minpoly_adjMatrix_addCayley (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    Squarefree (minpoly K ((addCayley (S : Set G)).adjMatrix K)) := by
  classical
  let A_K : Matrix G G K := (addCayley (S : Set G)).adjMatrix K
  let A_L : Matrix G G (AlgebraicClosure K) :=
    (addCayley (S : Set G)).adjMatrix (AlgebraicClosure K)
  let m : K[X] := minpoly K A_K
  have hm_int : IsIntegral K A_K := Algebra.IsIntegral.isIntegral A_K
  have hm_ne : m ≠ 0 := minpoly.ne_zero hm_int
  intro d hd
  by_contra hd_nunit
  have hd_ne : d ≠ 0 := fun hd0 ↦ hm_ne (by
    change d * d ∣ m at hd
    rw [hd0, zero_mul, zero_dvd_iff] at hd
    exact hd)
  obtain ⟨p, hp_irr, hp_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nunit hd_ne
  have hpp_dvd_m : p * p ∣ m := dvd_trans (mul_dvd_mul hp_dvd_d hp_dvd_d) hd
  obtain ⟨r, hr⟩ := hpp_dvd_m
  let q : K[X] := p * r
  have hm_pq : m = p * q := by
    dsimp [q]
    rw [hr, mul_assoc]
  have hp_dvd_q : p ∣ q := dvd_mul_right p r
  have hq_ne : q ≠ 0 := fun hq0 ↦ hm_ne (by rw [hm_pq, hq0, mul_zero])
  have haeval_q_ne : Polynomial.aeval A_K q ≠ 0 := by
    intro hq0
    have hm_dvd_q : m ∣ q := minpoly.dvd K A_K hq0
    obtain ⟨u, hu⟩ := hm_dvd_q
    have h1 : q * 1 = q * (p * u) := by
      calc
        q * 1 = q := mul_one q
        _ = m * u := hu
        _ = p * q * u := by rw [hm_pq]
        _ = q * (p * u) := by ring
    have hpu : p * u = 1 := mul_left_cancel₀ hq_ne h1.symm
    exact hp_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, hpu⟩)
  let i : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hAL_eq : A_L = A_K.map i := adjMatrix_algClosure_eq_map K (addCayley (S : Set G))
  have haeval_AL_m : Polynomial.aeval A_L (m.map i) = 0 := by
    rw [hAL_eq, aeval_matrix_map, minpoly.aeval]
    ext u v
    simp
  have haeval_AL_q : Polynomial.aeval A_L (q.map i) ≠ 0 := by
    rw [hAL_eq, aeval_matrix_map]
    intro hzero
    apply haeval_q_ne
    ext u v
    have huv := congrFun (congrFun hzero u) v
    simpa [Matrix.map_apply] using huv
  let D : Matrix (AddChar G (AlgebraicClosure K)) (AddChar G (AlgebraicClosure K))
      (AlgebraicClosure K) := Matrix.diagonal (fun ψ ↦ charSum S ψ)
  have hFF : dftMatrix K G * dftMatrixInv K G = 1 := dftMatrix_mul_dftMatrixInv K G hchar
  have hFF' : dftMatrixInv K G * dftMatrix K G = 1 := dftMatrixInv_mul_dftMatrix K G hchar
  have hAL_conj : A_L = dftMatrix K G * D * dftMatrixInv K G := by
    calc
      A_L = 1 * A_L * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (dftMatrix K G * dftMatrixInv K G) * A_L * (dftMatrix K G * dftMatrixInv K G) := by
        rw [hFF]
      _ = dftMatrix K G * (dftMatrixInv K G * A_L * dftMatrix K G) * dftMatrixInv K G := by
        simp only [Matrix.mul_assoc]
      _ = dftMatrix K G * D * dftMatrixInv K G := by
        rw [dft_diagonalize K hS hchar]
  have haeval_D_m : Polynomial.aeval D (m.map i) = 0 := by
    have h0 :
        (dftMatrix K G * Polynomial.aeval D (m.map i) * dftMatrixInv K G :
          Matrix G G (AlgebraicClosure K)) = 0 := by
      rw [← aeval_conj_matrix _ _ hFF hFF', ← hAL_conj, haeval_AL_m]
    calc
      Polynomial.aeval D (m.map i)
          = Polynomial.aeval D (m.map i) * 1 := (Matrix.mul_one _).symm
      _ = Polynomial.aeval D (m.map i) * (dftMatrixInv K G * dftMatrix K G) := by rw [hFF']
      _ = (1 * Polynomial.aeval D (m.map i)) * dftMatrixInv K G * dftMatrix K G := by
        rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = ((dftMatrixInv K G * dftMatrix K G) * Polynomial.aeval D (m.map i)) *
            dftMatrixInv K G * dftMatrix K G := by
        rw [hFF']
      _ = (dftMatrixInv K G * (dftMatrix K G * Polynomial.aeval D (m.map i))) *
            dftMatrixInv K G * dftMatrix K G := by
        rw [Matrix.mul_assoc (dftMatrixInv K G)]
      _ = dftMatrixInv K G *
            (dftMatrix K G * Polynomial.aeval D (m.map i) * dftMatrixInv K G) *
            dftMatrix K G := by
        rw [Matrix.mul_assoc (dftMatrixInv K G)]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have haeval_D_q : Polynomial.aeval D (q.map i) ≠ 0 := by
    intro h0
    apply haeval_AL_q
    rw [hAL_conj, aeval_conj_matrix _ _ hFF hFF', h0, Matrix.mul_zero, Matrix.zero_mul]
  rw [aeval_diagonal_apply] at haeval_D_m haeval_D_q
  have hex_ψ : ∃ ψ : AddChar G (AlgebraicClosure K),
      Polynomial.aeval (charSum S ψ) (q.map i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply haeval_D_q
    ext ψ₁ ψ₂
    by_cases hψ : ψ₁ = ψ₂
    · subst hψ
      simpa using hall ψ₁
    · simp [hψ]
  obtain ⟨ψ, hψ_q⟩ := hex_ψ
  have hψ_m : Polynomial.aeval (charSum S ψ) (m.map i) = 0 := by
    have := congrFun (congrFun haeval_D_m ψ) ψ
    simpa using this
  have hψ_pq :
      Polynomial.aeval (charSum S ψ) p * Polynomial.aeval (charSum S ψ) q = 0 := by
    have h1 : Polynomial.aeval (charSum S ψ) (m.map i) =
        Polynomial.aeval (charSum S ψ) (p.map i) * Polynomial.aeval (charSum S ψ) (q.map i) := by
      rw [hm_pq, Polynomial.map_mul, map_mul]
    rw [hψ_m, Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap] at h1
    exact h1.symm
  have hψ_q' : Polynomial.aeval (charSum S ψ) q ≠ 0 := by
    rwa [Polynomial.aeval_map_algebraMap] at hψ_q
  have hψ_p : Polynomial.aeval (charSum S ψ) p = 0 :=
    (mul_eq_zero.mp hψ_pq).resolve_right hψ_q'
  have hmin_dvd_p : minpoly K (charSum S ψ) ∣ p := minpoly.dvd K (charSum S ψ) hψ_p
  have hmin_dvd_q : minpoly K (charSum S ψ) ∣ q := dvd_trans hmin_dvd_p hp_dvd_q
  exact hψ_q' (minpoly.dvd_iff.mp hmin_dvd_q)

end DftDiagonalization

/-! ### Section 4.2: Cyclotomic Containment and Maximal Real Subfield -/

section CyclotomicContainment

private lemma complex_star_eq_inv_of_pow_eq_one {N : ℕ} [NeZero N] {z : ℂ} (hz : z ^ N = 1) :
    star z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne N)).mp
      (by rw [← norm_pow, hz, norm_one])
  have hmul : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Corollary 4.2: for a symmetric connection set $S \subseteq G$, every
character sum $\lambda_\chi$ over $\mathbb{Q}(\zeta_{|G|})$ lies in the maximal real subfield
$\mathbb{Q}(\zeta_{|G|})^+$. -/
theorem charSum_mem_maximalRealSubfield {G : Type*} [AddCommGroup G] [Fintype G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G))
    (χ : AddChar G (CyclotomicField (Fintype.card G) ℚ)) :
    charSum S χ ∈ NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ) := by
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  calc
    star (φ (charSum S χ))
        = ∑ s ∈ S, star (φ (χ s)) := by rw [charSum_def, map_sum, star_sum]
    _ = ∑ s ∈ S, (φ (χ s))⁻¹ := by
      refine Finset.sum_congr rfl fun s _ ↦
        complex_star_eq_inv_of_pow_eq_one (N := Fintype.card G) ?_
      rw [← map_pow, addChar_apply_pow_card_eq_one, map_one]
    _ = ∑ s ∈ S, φ ((-χ) s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [AddChar.neg_apply', map_inv₀]
    _ = φ (charSum S (-χ)) := by rw [charSum_def, map_sum]
    _ = φ (charSum S χ) := by rw [charSum_neg_eq_charSum S hS χ]

/-- Corollary 4.2 (degree divisibility): $[\mathbb{Q}(\lambda_\chi) : \mathbb{Q}]$ divides
$[\mathbb{Q}(\zeta_{|G|})^+ : \mathbb{Q}]$. -/
theorem finrank_adjoin_charSum_dvd {G : Type*} [AddCommGroup G] [Fintype G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G))
    (χ : AddChar G (CyclotomicField (Fintype.card G) ℚ)) :
    Module.finrank ℚ
        (IntermediateField.adjoin ℚ
          ({charSum S χ} : Set (CyclotomicField (Fintype.card G) ℚ))) ∣
      Module.finrank ℚ
        (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ)) := by
  let K := CyclotomicField (Fintype.card G) ℚ
  let Kplus := NumberField.maximalRealSubfield K
  let x : Kplus := ⟨charSum S χ, charSum_mem_maximalRealSubfield hS χ⟩
  let E : IntermediateField ℚ Kplus := IntermediateField.adjoin ℚ ({x} : Set Kplus)
  have hmap : E.map (IsScalarTower.toAlgHom ℚ Kplus K) =
      IntermediateField.adjoin ℚ ({charSum S χ} : Set K) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  have hfin_eq :
      Module.finrank ℚ E =
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({charSum S χ} : Set K)) := by
    rw [← hmap]
    exact (IntermediateField.equivMap E (IsScalarTower.toAlgHom ℚ Kplus K)).toLinearEquiv.finrank_eq
  rw [← hfin_eq, ← Module.finrank_mul_finrank ℚ E Kplus]
  exact dvd_mul_right _ _

/-- For $|G| \ge 3$, the maximal real subfield $\mathbb{Q}(\zeta_{|G|})^+$ has degree
$\varphi(|G|) / 2$ over $\mathbb{Q}$. -/
theorem finrank_maximalRealSubfield_cyclotomicField (G : Type*) [AddCommGroup G] [Fintype G]
    (hcard : 3 ≤ Fintype.card G) :
    Module.finrank ℚ
        (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ)) =
      (Fintype.card G).totient / 2 := by
  have : IsCyclotomicExtension {Fintype.card G} ℚ (CyclotomicField (Fintype.card G) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (Fintype.card G) inferInstance ℚ _ _
  have hN2 : 2 < Fintype.card G := lt_of_lt_of_le (by decide) hcard
  have hCM : NumberField.IsCMField (CyclotomicField (Fintype.card G) ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField (Fintype.card G) ℚ)
      (S := {Fintype.card G}) ⟨Fintype.card G, Set.mem_singleton _, hN2⟩
  have hquad :
      Algebra.IsQuadraticExtension
        (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ))
        (CyclotomicField (Fintype.card G) ℚ) :=
    hCM.is_quadratic
  have hfin_top :
      Module.finrank
        (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ))
        (CyclotomicField (Fintype.card G) ℚ) = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two _ _
  have hfin_tot :
      Module.finrank ℚ (CyclotomicField (Fintype.card G) ℚ) = (Fintype.card G).totient :=
    IsCyclotomicExtension.finrank (CyclotomicField (Fintype.card G) ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega))
  have hmul :
      Module.finrank ℚ
        (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ)) * 2 =
      (Fintype.card G).totient := by
    rw [← hfin_top, ← hfin_tot]
    exact Module.finrank_mul_finrank ℚ _ _
  omega

/-- Over $\mathbb{C}$, every character sum $\lambda_\chi$ lies in
`Complex.cyclotomicIntermediateField (Fintype.card G)`. -/
theorem complex_charSum_mem_cyclotomicIntermediateField {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (χ : AddChar G ℂ) :
    charSum S χ ∈ Complex.cyclotomicIntermediateField (Fintype.card G) := by
  rw [charSum_def]
  exact sum_mem fun s _ ↦
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (addChar_apply_pow_card_eq_one χ s)

/-- Over $\mathbb{C}$, every character sum $\lambda_\chi$ for a symmetric connection set has
imaginary part $0$. -/
theorem complex_charSum_im_eq_zero {G : Type*} [AddCommGroup G] [Finite G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) (χ : AddChar G ℂ) :
    (charSum S χ).im = 0 := by
  let F : Fintype G := Fintype.ofFinite G
  have : NeZero (@Fintype.card G F) := ⟨@Fintype.card_ne_zero G F ⟨0⟩⟩
  have hconj : star (charSum S χ) = charSum S χ := by
    calc
      star (charSum S χ)
          = star (∑ s ∈ S, χ s) := rfl
      _ = ∑ s ∈ S, star (χ s) := by rw [star_sum]
      _ = ∑ s ∈ S, (χ s)⁻¹ :=
        Finset.sum_congr rfl fun s _ ↦
          complex_star_eq_inv_of_pow_eq_one (N := @Fintype.card G F)
            (@addChar_apply_pow_card_eq_one G ℂ _ F _ χ s)
      _ = ∑ s ∈ S, (-χ) s :=
        Finset.sum_congr rfl fun s _ ↦ (AddChar.neg_apply' χ s).symm
      _ = charSum S (-χ) := rfl
      _ = charSum S χ := charSum_neg_eq_charSum S hS χ
  exact Complex.conj_eq_iff_im.mp hconj

end CyclotomicContainment

/-! ### Section 5: Galois Action on Character Sums, Orbit Partition, and Coprimality -/

section GaloisOrbits

/-- Lemma 5.1: under the canonical isomorphism
$\mathrm{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q}) \simeq^* (\mathbb{Z}/N\mathbb{Z})^\times$
($N = |G|$), the Galois automorphism $\sigma$ corresponding to
$a \in (\mathbb{Z}/N\mathbb{Z})^\times$ acts on character sums by
$\sigma(\lambda_\chi) = \lambda_{\chi^a}$. -/
theorem galois_action_charSum {G : Type*} [AddCommGroup G] [Fintype G] (S : Finset G)
    (σ : CyclotomicField (Fintype.card G) ℚ ≃ₐ[ℚ] CyclotomicField (Fintype.card G) ℚ)
    (χ : AddChar G (CyclotomicField (Fintype.card G) ℚ)) :
    let a : (ZMod (Fintype.card G))ˣ :=
      @IsCyclotomicExtension.autEquivPow (Fintype.card G) inferInstance ℚ _
        (CyclotomicField (Fintype.card G) ℚ) _ _ _
        (@CyclotomicField.isCyclotomicExtension (Fintype.card G) inferInstance ℚ _ _)
        (Polynomial.cyclotomic.irreducible_rat Fintype.card_pos) σ
    σ (charSum S χ) = charSum S (χ ^ (a : ZMod (Fintype.card G)).val) := by
  have hcyc : IsCyclotomicExtension {Fintype.card G} ℚ (CyclotomicField (Fintype.card G) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (Fintype.card G) inferInstance ℚ _ _
  intro a
  dsimp only [a]
  rw [charSum_def, charSum_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [@IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (Fintype.card G) inferInstance ℚ _
    (CyclotomicField (Fintype.card G) ℚ) _ _ _ hcyc
    (Polynomial.cyclotomic.irreducible_rat Fintype.card_pos) σ (χ s)
    (addChar_apply_pow_card_eq_one χ s)]
  rfl

/-- Definition 5.3: the finite set of Cayley eigenvalues
$\{\lambda_\chi : \chi \in \widehat{G}\}$ in $\overline{K}$. -/
noncomputable def cayleyEigenvalues (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (S : Finset G) : Finset (AlgebraicClosure K) :=
  let _ := Classical.decEq (AlgebraicClosure K)
  Finset.univ.image (charSum S)

/-- Definitional unfolding of `cayleyEigenvalues`. -/
lemma cayleyEigenvalues_def (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (S : Finset G) :
    cayleyEigenvalues K G S =
      let _ := Classical.decEq (AlgebraicClosure K)
      Finset.univ.image (charSum S) :=
  rfl

/-- Membership characterization for `cayleyEigenvalues`. -/
@[simp]
lemma mem_cayleyEigenvalues_iff (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (S : Finset G) (x : AlgebraicClosure K) :
    x ∈ cayleyEigenvalues K G S ↔ ∃ χ : AddChar G (AlgebraicClosure K), charSum S χ = x := by
  classical
  rw [cayleyEigenvalues_def, Finset.mem_image]
  exact ⟨fun ⟨χ, _, h⟩ ↦ ⟨χ, h⟩, fun ⟨χ, h⟩ ↦ ⟨χ, Finset.mem_univ χ, h⟩⟩

/-- The Galois orbit of an algebraic element $x \in \overline{K}$ over $K$, realized as the
finite set of roots in $\overline{K}$ of `minpoly K x`. -/
noncomputable def galoisOrbit (K : Type*) [Field K] (x : AlgebraicClosure K) :
    Finset (AlgebraicClosure K) :=
  let _ := Classical.decEq (AlgebraicClosure K)
  ((minpoly K x).aroots (AlgebraicClosure K)).toFinset

/-- Definitional unfolding of `galoisOrbit`. -/
lemma galoisOrbit_def (K : Type*) [Field K] (x : AlgebraicClosure K) :
    galoisOrbit K x =
      let _ := Classical.decEq (AlgebraicClosure K)
      ((minpoly K x).aroots (AlgebraicClosure K)).toFinset :=
  rfl

/-- Two elements of $\overline{K}$ lie in the same `galoisOrbit K x` if and only if they have the
same minimal polynomial over $K$. -/
theorem mem_galoisOrbit_iff_minpoly_eq (K : Type*) [Field K] (x y : AlgebraicClosure K) :
    y ∈ galoisOrbit K x ↔ minpoly K y = minpoly K x := by
  classical
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hm_ne : minpoly K x ≠ 0 := minpoly.ne_zero hx_int
  rw [galoisOrbit_def, Multiset.mem_toFinset, Polynomial.mem_aroots]
  refine ⟨fun ⟨_, hy⟩ ↦ minpoly.eq_of_root (Algebra.IsAlgebraic.isAlgebraic x) hy,
    fun hmy ↦ ⟨hm_ne, ?_⟩⟩
  rw [← hmy]
  exact minpoly.aeval K y

/-- Two elements of $\overline{K}$ lie in the same `galoisOrbit K x` if and only if some
$K$-automorphism of $\overline{K}$ maps $x$ to $y$. -/
theorem mem_galoisOrbit_iff_exists_algEquiv (K : Type*) [Field K] (x y : AlgebraicClosure K) :
    y ∈ galoisOrbit K x ↔ ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ x = y := by
  rw [mem_galoisOrbit_iff_minpoly_eq, Normal.minpoly_eq_iff_mem_orbit]
  rfl

/-- Every element $x \in \overline{K}$ belongs to `galoisOrbit K x`. -/
@[simp]
theorem self_mem_galoisOrbit (K : Type*) [Field K] (x : AlgebraicClosure K) :
    x ∈ galoisOrbit K x :=
  (mem_galoisOrbit_iff_minpoly_eq K x x).mpr rfl

/-- `galoisOrbit K x` is always nonempty. -/
theorem galoisOrbit_nonempty (K : Type*) [Field K] (x : AlgebraicClosure K) :
    (galoisOrbit K x).Nonempty :=
  ⟨x, self_mem_galoisOrbit K x⟩

/-- If $y \in \mathrm{galoisOrbit}\ K\ x$, then $\mathrm{galoisOrbit}\ K\ y =
\mathrm{galoisOrbit}\ K\ x$. -/
theorem galoisOrbit_eq_of_mem {K : Type*} [Field K] {x y : AlgebraicClosure K}
    (hy : y ∈ galoisOrbit K x) :
    galoisOrbit K y = galoisOrbit K x := by
  ext z
  rw [mem_galoisOrbit_iff_minpoly_eq, mem_galoisOrbit_iff_minpoly_eq,
    (mem_galoisOrbit_iff_minpoly_eq K x y).mp hy]

/-- Distinct Galois orbits in $\overline{K}$ are disjoint. -/
theorem disjoint_galoisOrbit_of_ne (K : Type*) [Field K] {x y : AlgebraicClosure K}
    (hne : galoisOrbit K x ≠ galoisOrbit K y) :
    Disjoint (galoisOrbit K x) (galoisOrbit K y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact hne ((galoisOrbit_eq_of_mem hzx).symm.trans (galoisOrbit_eq_of_mem hzy))

/-- Definition 5.3: the partition $\mathcal{O}_K(G, S)$ of the Cayley
eigenvalues in $\overline{K}$ into $\mathrm{Gal}(\overline{K}/K)$-orbits. -/
noncomputable def orbitPartition (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (S : Finset G) : Finset (Finset (AlgebraicClosure K)) :=
  let _ := Classical.decEq (AlgebraicClosure K)
  (cayleyEigenvalues K G S).image (galoisOrbit K)

/-- Definitional unfolding of `orbitPartition`. -/
lemma orbitPartition_def (K G : Type*) [Field K] [AddCommGroup G] [Fintype G] (S : Finset G) :
    orbitPartition K G S =
      let _ := Classical.decEq (AlgebraicClosure K)
      (cayleyEigenvalues K G S).image (galoisOrbit K) :=
  rfl

/-- Membership characterization for `orbitPartition`. -/
lemma mem_orbitPartition_iff {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 : Finset (AlgebraicClosure K)} :
    𝒪 ∈ orbitPartition K G S ↔ ∃ x ∈ cayleyEigenvalues K G S, galoisOrbit K x = 𝒪 := by
  classical
  rw [orbitPartition_def, Finset.mem_image]

/-- Every orbit in `orbitPartition K G S` is nonempty. -/
theorem nonempty_of_mem_orbitPartition {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    𝒪.Nonempty := by
  obtain ⟨x, _, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
  exact galoisOrbit_nonempty K x

/-- Distinct orbits in `orbitPartition K G S` are disjoint. -/
theorem disjoint_of_mem_orbitPartition {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 𝒪' : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) (h𝒪' : 𝒪' ∈ orbitPartition K G S) (hne : 𝒪 ≠ 𝒪') :
    Disjoint 𝒪 𝒪' := by
  obtain ⟨x, _, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
  obtain ⟨y, _, rfl⟩ := mem_orbitPartition_iff.mp h𝒪'
  exact disjoint_galoisOrbit_of_ne K hne

/-- Definition 5.3: the monic minimal polynomial $\Psi_{\mathcal{O}, K} \in
K[X]$ of any element of an orbit $\mathcal{O} \in \mathcal{O}_K(G, S)$ (and $1$ on the empty set).
-/
noncomputable def orbitMinpoly (K G : Type*) [Field K]
    (_S : Finset G) (𝒪 : Finset (AlgebraicClosure K)) : K[X] :=
  if h : 𝒪.Nonempty then minpoly K h.choose else 1

/-- For any orbit $\mathcal{O} \in \mathcal{O}_K(G, S)$ and any element $x \in \mathcal{O}$,
$\Psi_{\mathcal{O}, K} = m_{x, K}$. -/
theorem orbitMinpoly_eq_minpoly_of_mem {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S)
    {x : AlgebraicClosure K} (hx : x ∈ 𝒪) :
    orbitMinpoly K G S 𝒪 = minpoly K x := by
  obtain ⟨y, _, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
  have hne : (galoisOrbit K y).Nonempty := ⟨x, hx⟩
  rw [orbitMinpoly, dite_eq_left hne]
  exact ((mem_galoisOrbit_iff_minpoly_eq K y hne.choose).mp hne.choose_spec).trans
    ((mem_galoisOrbit_iff_minpoly_eq K y x).mp hx).symm

/-- For every orbit $\mathcal{O} \in \mathcal{O}_K(G, S)$, $\Psi_{\mathcal{O}, K}$ is monic. -/
theorem monic_orbitMinpoly {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    (orbitMinpoly K G S 𝒪).Monic := by
  obtain ⟨x, hx⟩ := nonempty_of_mem_orbitPartition h𝒪
  rw [orbitMinpoly_eq_minpoly_of_mem h𝒪 hx]
  exact minpoly.monic (Algebra.IsIntegral.isIntegral x)

/-- For every orbit $\mathcal{O} \in \mathcal{O}_K(G, S)$, $\Psi_{\mathcal{O}, K}$ is
irreducible in $K[X]$. -/
theorem irreducible_orbitMinpoly {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    Irreducible (orbitMinpoly K G S 𝒪) := by
  obtain ⟨x, hx⟩ := nonempty_of_mem_orbitPartition h𝒪
  rw [orbitMinpoly_eq_minpoly_of_mem h𝒪 hx]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral x)

/-- When $\mathrm{char}(K) \nmid |G|$, the degree of $\Psi_{\mathcal{O}, K}$ equals the
orbit cardinality $|\mathcal{O}|$. -/
theorem natDegree_orbitMinpoly_eq_card {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} (hchar : ¬ (ringChar K ∣ Fintype.card G))
    {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    (orbitMinpoly K G S 𝒪).natDegree = 𝒪.card := by
  classical
  obtain ⟨y, hy_eig, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
  obtain ⟨χ, rfl⟩ := (mem_cayleyEigenvalues_iff K G S y).mp hy_eig
  rw [orbitMinpoly_eq_minpoly_of_mem h𝒪 (self_mem_galoisOrbit K (charSum S χ))]
  let N := Fintype.card G
  have hNK : (N : K) ≠ 0 := fun h ↦ hchar ((CharP.cast_eq_zero_iff K (ringChar K) N).mp h)
  have hsep_cycl : (X ^ N - 1 : K[X]).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C (1 : K) hNK one_ne_zero
  have hsep_gen :
      ∀ z ∈ (S.image (fun s ↦ χ s) : Set (AlgebraicClosure K)), IsSeparable K z := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨s, _, rfl⟩
    have hroot : Polynomial.aeval (χ s) (X ^ N - 1 : K[X]) = 0 := by
      simp [N, addChar_apply_pow_card_eq_one χ s]
    exact hsep_cycl.of_dvd (minpoly.dvd K (χ s) hroot)
  have hsep_adj :
      Algebra.IsSeparable K
        (IntermediateField.adjoin K (S.image (fun s ↦ χ s) : Set (AlgebraicClosure K))) :=
    (@IntermediateField.isSeparable_adjoin_iff_isSeparable K (AlgebraicClosure K) _ _ _ _).mpr
      hsep_gen
  have hmem_adj :
      charSum S χ ∈
        IntermediateField.adjoin K (S.image (fun s ↦ χ s) : Set (AlgebraicClosure K)) := by
    rw [charSum_def]
    exact sum_mem fun s hs ↦
      IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
  have hsep_charSum : IsSeparable K (charSum S χ) := by
    let E := IntermediateField.adjoin K (S.image (fun s ↦ χ s) : Set (AlgebraicClosure K))
    let z : E := ⟨charSum S χ, hmem_adj⟩
    have hz : IsSeparable K z := @Algebra.IsSeparable.isSeparable K E _ _ _ hsep_adj z
    simpa [z] using hz.map (E.val)
  have hsep_map :
      ((minpoly K (charSum S χ)).map (algebraMap K (AlgebraicClosure K))).Separable :=
    Polynomial.Separable.map hsep_charSum
  have hsplits :
      ((minpoly K (charSum S χ)).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  rw [galoisOrbit_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep_map),
    splits_iff_card_roots.mp hsplits, natDegree_map]

/-- Lemma 5.4: for distinct orbits $\mathcal{O} \ne \mathcal{O}'$ in
$\mathcal{O}_K(G, S)$, the minimal polynomials $\Psi_{\mathcal{O}, K}$ and $\Psi_{\mathcal{O}', K}$
are coprime in $K[X]$. -/
theorem isCoprime_orbitMinpoly {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 𝒪' : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) (h𝒪' : 𝒪' ∈ orbitPartition K G S) (hne : 𝒪 ≠ 𝒪') :
    IsCoprime (orbitMinpoly K G S 𝒪) (orbitMinpoly K G S 𝒪') := by
  have hirr : Irreducible (orbitMinpoly K G S 𝒪) := irreducible_orbitMinpoly h𝒪
  have hirr' : Irreducible (orbitMinpoly K G S 𝒪') := irreducible_orbitMinpoly h𝒪'
  rw [hirr.coprime_iff_not_dvd]
  intro hdvd
  have hassoc : Associated (orbitMinpoly K G S 𝒪) (orbitMinpoly K G S 𝒪') := by
    obtain ⟨c, hc⟩ := hdvd
    have hc_unit : IsUnit c := (hirr'.isUnit_or_isUnit hc).resolve_left hirr.not_isUnit
    exact ⟨hc_unit.unit, hc.symm⟩
  have heq_poly : orbitMinpoly K G S 𝒪 = orbitMinpoly K G S 𝒪' :=
    Polynomial.eq_of_monic_of_associated (monic_orbitMinpoly h𝒪) (monic_orbitMinpoly h𝒪') hassoc
  obtain ⟨x, hx⟩ := nonempty_of_mem_orbitPartition h𝒪
  obtain ⟨y, hy_eig, hy_orb⟩ := mem_orbitPartition_iff.mp h𝒪'
  have hmin_x : minpoly K x = minpoly K y := by
    rw [← orbitMinpoly_eq_minpoly_of_mem h𝒪 hx, heq_poly,
      orbitMinpoly_eq_minpoly_of_mem h𝒪' (hy_orb ▸ self_mem_galoisOrbit K y)]
  have hx' : x ∈ 𝒪' := by
    rw [← hy_orb, mem_galoisOrbit_iff_minpoly_eq]
    exact hmin_x
  exact Finset.disjoint_left.mp (disjoint_of_mem_orbitPartition h𝒪 h𝒪' hne) hx hx'

end GaloisOrbits

end Papers.arxiv_2609_09222
