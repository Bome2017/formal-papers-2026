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

public import Papers.arxiv_2609_09222.MainDecomposition
public import Papers.arxiv_2609_09222.IntegralAndBoseMesner
public import Papers.arxiv_2609_09222.CyclicAndProducts
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Discriminant

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group Algebra Decomposition, $C_7$ Example, and Integral Spectral Orders

This module formalizes the remaining claims of Sections 19 and 22 of `arXiv:2609.09222`:

1. **Wedderburn decomposition of $K[G]$ (Section 19, Proposition 19.1 and Example 19.5)**:
   over the splitting field $M$ of $X^{|G|} - 1$ over $K$ when
   $\mathrm{char}(K) \nmid |G|$, defines the $\mathrm{Gal}(M/K)$-orbit partition
   `orbitCharPartition K G` of $\widehat{G} = \mathrm{AddChar}\ G\ M$ and well-defined orbit
   fields `orbitCharField K G 𝒪` of dimension $|\mathcal{O}|$, proves
   $K[G] \simeq_a[K] \prod_{\mathcal{O}} L_{\mathcal{O}}$ (`addMonoidAlgebraEquivPiOrbitField`)
   with rational subfield containment in $\mathbb{Q}(\zeta_{|G|})$
   (`orbitCharField_le_cyclotomic_rat`), and verifies
   $\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(C_7) = 4 < 7 = \dim_{\mathbb{Q}} \mathcal{M}$
   (`example_C7_lt_boseMesner`).
2. **Discriminant and orders of $\mathcal{A}_{\mathbb{Z}}(\mathrm{Cay}(G, S))$ (Section 22,
   Proposition 22.1, Example 22.2, and cyclic order inclusion)**:
   proves the general discriminant formula
   $\mathrm{disc}_{\mathbb{Z}}(\{I, A, \ldots, A^{r-1}\}) = \mathrm{disc}(m_{G, S, \mathbb{Q}})$
   (`discr_integralSpectralAlgebraBasis`), evaluates $\mathrm{disc}(\mathcal{A}_{\mathbb{Z}}(Q_2))
   = 256$ (`discr_integralSpectralAlgebra_Q2`) and index $[\mathbb{Z}^3 : \mathbb{Z}[A_{Q_2}]]
   = 16$ (`index_integralSpectralAlgebra_Q2`), identifies
   $\mathbb{Z}[\zeta_d + \zeta_d^{-1}] = \mathcal{O}_{\mathbb{Q}(\zeta_d)^+}$
   (`ringOfIntegers_maximalRealSubfield_eq_adjoin`), and establishes the injective integral
   Wedderburn embedding $\mathcal{A}_{\mathbb{Z}}(C_n) \hookrightarrow
   \prod_{d \mid n} \mathcal{O}_{\mathbb{Q}(\zeta_d)^+}$
   (`integralSpectralAlgebra_cyclic_inclusion`).

## Main declarations

- `Papers.arxiv_2609_09222.galoisActChar`,
  `Papers.arxiv_2609_09222.charGaloisOrbit`,
  `Papers.arxiv_2609_09222.mem_charGaloisOrbit_iff`,
  `Papers.arxiv_2609_09222.orbitCharPartition`,
  `Papers.arxiv_2609_09222.mem_orbitCharPartition_iff`,
  `Papers.arxiv_2609_09222.orbitCharField`,
  `Papers.arxiv_2609_09222.addChar_card_splittingField`,
  `Papers.arxiv_2609_09222.sum_addChar_splittingField_eq_ite`,
  `Papers.arxiv_2609_09222.orbitCharField_eq_adjoin_of_mem`,
  `Papers.arxiv_2609_09222.finrank_orbitCharField_eq_card`,
  `Papers.arxiv_2609_09222.addMonoidAlgebraEquivPiOrbitField`,
  `Papers.arxiv_2609_09222.orbitCharField_le_cyclotomic_rat`,
  `Papers.arxiv_2609_09222.example_C7_lt_boseMesner`.
- `Papers.arxiv_2609_09222.integralToRationalAlgHom`,
  `Papers.arxiv_2609_09222.discr_integralSpectralAlgebraBasis`,
  `Papers.arxiv_2609_09222.discr_integralSpectralAlgebra_Q2`,
  `Papers.arxiv_2609_09222.index_integralSpectralAlgebra_Q2`,
  `Papers.arxiv_2609_09222.add_inv_mem_maximalReal`,
  `Papers.arxiv_2609_09222.ringOfIntegers_maximalRealSubfield_eq_adjoin`,
  `Papers.arxiv_2609_09222.integralSpectralAlgebra_cyclic_inclusion`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections 19
and 22):
- Section 19 (Proposition 19.1, Example 19.5): `addMonoidAlgebraEquivPiOrbitField`,
  `orbitCharField_le_cyclotomic_rat`, `example_C7_lt_boseMesner`.
- Section 22 (Proposition 22.1, Example 22.2, cyclic orders):
  `discr_integralSpectralAlgebraBasis`, `discr_integralSpectralAlgebra_Q2`,
  `index_integralSpectralAlgebra_Q2`, `ringOfIntegers_maximalRealSubfield_eq_adjoin`,
  `integralSpectralAlgebra_cyclic_inclusion`.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 19: Wedderburn Decomposition of $K[G]$ and $C_7$ Example -/

section GroupAlgebraWedderburn

/-- Scoped `Fintype` instance on `AddChar G (SplittingField (X ^ |G| - 1))`. -/
noncomputable scoped instance instFintypeAddCharSplittingField (K G : Type*) [Field K]
    [AddCommGroup G] [Fintype G] :
    Fintype (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) := by
  classical
  let M := Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])
  let P : M[X] := X ^ Fintype.card G - 1
  have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero Fintype.card_pos 1
  let instRoots : Fintype {ζ : M // ζ ^ Fintype.card G = 1} :=
    Fintype.ofEquiv {ζ : M // ζ ∈ P.roots.toFinset}
      (Equiv.subtypeEquivRight fun ζ ↦ by simp [P, mem_roots hP_ne, sub_eq_zero]).symm
  let instPi : Fintype (G → {ζ : M // ζ ^ Fintype.card G = 1}) :=
    @Pi.instFintype G _ _ _ (fun _ ↦ instRoots)
  exact @Fintype.ofInjective (AddChar G M) (G → {ζ : M // ζ ^ Fintype.card G = 1}) instPi
    (fun χ g ↦ ⟨χ g, addChar_apply_pow_card_eq_one χ g⟩)
    (fun _ _ h ↦ DFunLike.ext _ _ fun g ↦ congrArg Subtype.val (congrFun h g))

/-- Galois action of `Gal(M / K)` on `AddChar G M`, where `M = SplittingField (X ^ |G| - 1)`. -/
@[expose] def galoisActChar {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (σ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
      Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])) where
  toFun g := σ (ψ g)
  map_zero_eq_one' := by rw [AddChar.map_zero_eq_one, map_one]
  map_add_eq_mul' a b := by rw [AddChar.map_add_eq_mul, map_mul]

/-- Evaluation of `galoisActChar` at a group element. -/
@[simp]
lemma galoisActChar_apply {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (σ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
      Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) (g : G) :
    galoisActChar σ ψ g = σ (ψ g) :=
  rfl

private lemma galoisActChar_one {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    galoisActChar (1 : _ ≃ₐ[K] _) ψ = ψ := by
  ext g; rfl

private lemma galoisActChar_mul {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (σ τ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
      Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    galoisActChar (σ * τ) ψ = galoisActChar σ (galoisActChar τ ψ) := by
  ext g; rfl

/-- The Galois orbit of $\psi \in \mathrm{AddChar}\ G\ M$ under $\mathrm{Gal}(M/K)$. -/
noncomputable def charGaloisOrbit (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    Finset (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) := by
  classical
  exact Finset.univ.filter fun ψ' ↦
    ∃ σ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
      Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]),
      galoisActChar σ ψ = ψ'

/-- Membership characterization for `charGaloisOrbit`. -/
@[simp]
lemma mem_charGaloisOrbit_iff (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (ψ ψ' : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    ψ' ∈ charGaloisOrbit K G ψ ↔
      ∃ σ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
        Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]),
        galoisActChar σ ψ = ψ' := by
  classical
  simp [charGaloisOrbit]

/-- Partition of `AddChar G M` into $\mathrm{Gal}(M/K)$-orbits. -/
noncomputable def orbitCharPartition (K G : Type*) [Field K] [AddCommGroup G] [Fintype G] :
    Finset (Finset (AddChar G
      (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])))) := by
  classical
  exact Finset.univ.image (charGaloisOrbit K G)

/-- Membership characterization for `orbitCharPartition`. -/
@[simp]
lemma mem_orbitCharPartition_iff (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (𝒪 : Finset (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])))) :
    𝒪 ∈ orbitCharPartition K G ↔
      ∃ ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])),
        charGaloisOrbit K G ψ = 𝒪 := by
  classical
  simp [orbitCharPartition]

/-- The intermediate field $L_{\mathcal{O}} = K(\psi(g) : g \in G)$ associated with a character
orbit $\mathcal{O}$ in `SplittingField (X ^ |G| - 1)`. -/
noncomputable def orbitCharField (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (𝒪 : Finset (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])))) :
    IntermediateField K (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])) :=
  if h : 𝒪.Nonempty then IntermediateField.adjoin K (Set.range (h.choose : G → _)) else ⊥

private noncomputable def splittingEmbAlgClosure (K G : Type*) [Field K] [Fintype G] :
    Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) →ₐ[K] AlgebraicClosure K :=
  Polynomial.IsSplittingField.lift _ (X ^ Fintype.card G - 1 : K[X]) (IsAlgClosed.splits _)

private noncomputable def addCharSplittingEquivAlgClosure (K G : Type*) [Field K]
    [AddCommGroup G] [Fintype G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])) ≃
      AddChar G (AlgebraicClosure K) := by
  classical
  let N := Fintype.card G
  let M := Polynomial.SplittingField (X ^ N - 1 : K[X])
  let L := AlgebraicClosure K
  let ι : M →ₐ[K] L := splittingEmbAlgClosure K G
  have hinj : Function.Injective ι := RingHom.injective ι.toRingHom
  have hNK : (N : K) ≠ 0 := fun h ↦ hchar ((CharP.cast_eq_zero_iff K (ringChar K) N).mp h)
  have hNM : (N : M) ≠ 0 := by
    rw [← map_natCast (algebraMap K M)]
    exact fun h ↦ hNK ((RingHom.injective (algebraMap K M)) (h.trans (map_zero _).symm))
  have hNL : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact fun h ↦ hNK ((RingHom.injective (algebraMap K L)) (h.trans (map_zero _).symm))
  let PM : M[X] := X ^ N - 1
  let PL : L[X] := X ^ N - 1
  have hPM_ne : PM ≠ 0 := X_pow_sub_C_ne_zero Fintype.card_pos 1
  have hPL_ne : PL ≠ 0 := X_pow_sub_C_ne_zero Fintype.card_pos 1
  have hPM_sep : PM.Separable := by
    simpa [PM] using Polynomial.separable_X_pow_sub_C (1 : M) hNM one_ne_zero
  have hPL_sep : PL.Separable := by
    simpa [PL] using Polynomial.separable_X_pow_sub_C (1 : L) hNL one_ne_zero
  have hPM_splits : PM.Splits := by
    have hs := Polynomial.SplittingField.splits (X ^ N - 1 : K[X])
    rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at hs
  have hPM_card : PM.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hPM_sep),
      splits_iff_card_roots.mp hPM_splits,
      show PM.natDegree = N by simpa [PM] using natDegree_X_pow_sub_C (1 : M)]
  have hPL_card : PL.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hPL_sep),
      splits_iff_card_roots.mp (IsAlgClosed.splits PL),
      show PL.natDegree = N by simpa [PL] using natDegree_X_pow_sub_C (1 : L)]
  have himg_eq : PM.roots.toFinset.image ι = PL.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [Finset.card_image_of_injective _ hinj, hPM_card, hPL_card])
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hPM_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero] at hx
    rw [Multiset.mem_toFinset, mem_roots hPL_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero, ← map_pow, hx, map_one]
  have hsurj_roots : ∀ y : L, y ^ N = 1 → ∃ x : M, ι x = y := fun y hy ↦ by
    have hy_mem : y ∈ PL.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hPL_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
        sub_eq_zero]; exact hy
    rw [← himg_eq, Finset.mem_image] at hy_mem
    obtain ⟨x, _, hxy⟩ := hy_mem
    exact ⟨x, hxy⟩
  refine Equiv.ofBijective (fun ψ ↦
    { toFun := fun g ↦ ι (ψ g)
      map_zero_eq_one' := by rw [AddChar.map_zero_eq_one, map_one]
      map_add_eq_mul' := fun a b ↦ by rw [AddChar.map_add_eq_mul, map_mul] }) ⟨?_, ?_⟩
  · intro ψ₁ ψ₂ h; ext g; exact hinj (DFunLike.congr_fun h g)
  · intro χ
    choose φ hφ using fun g : G ↦ hsurj_roots (χ g) (addChar_apply_pow_card_eq_one χ g)
    refine ⟨{ toFun := φ
              map_zero_eq_one' := hinj (by rw [hφ 0, AddChar.map_zero_eq_one, map_one])
              map_add_eq_mul' := fun a b ↦
                hinj (by rw [hφ (a + b), AddChar.map_add_eq_mul, map_mul, hφ a, hφ b]) },
      by ext g; exact hφ g⟩

private lemma addCharSplittingEquivAlgClosure_apply (K G : Type*) [Field K] [AddCommGroup G]
    [Fintype G] (hchar : ¬ (ringChar K ∣ Fintype.card G))
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) (g : G) :
    addCharSplittingEquivAlgClosure K G hchar ψ g = splittingEmbAlgClosure K G (ψ g) := by
  dsimp [addCharSplittingEquivAlgClosure]; rfl

/-- Proposition 19.1 (`\label{prop:groupalg}`): when $\mathrm{char}(K) \nmid |G|$, the character
group $\mathrm{AddChar}\ G\ M$ over $M = \mathrm{SplittingField}(X^{|G|} - 1)$ has cardinality
$|G|$. -/
theorem addChar_card_splittingField (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    Fintype.card (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) =
      Fintype.card G := by
  rw [Fintype.card_congr (addCharSplittingEquivAlgClosure K G hchar)]
  exact card_addChar_algClosure_eq K G hchar

/-- Proposition 19.1: column orthogonality of characters over
$M = \mathrm{SplittingField}(X^{|G|} - 1)$ when $\mathrm{char}(K) \nmid |G|$. -/
theorem sum_addChar_splittingField_eq_ite (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) (g : G) :
    ∑ ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])), ψ g =
      if g = 0 then
        (Fintype.card G : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))
      else 0 := by
  classical
  let N := Fintype.card G
  let M := Polynomial.SplittingField (X ^ N - 1 : K[X])
  let L := AlgebraicClosure K
  let ι : M →ₐ[K] L := splittingEmbAlgClosure K G
  apply RingHom.injective ι.toRingHom
  rw [map_sum]
  have hsum : (∑ ψ : AddChar G M, ι.toRingHom (ψ g)) = ∑ χ : AddChar G L, χ g :=
    Fintype.sum_equiv (addCharSplittingEquivAlgClosure K G hchar)
      (fun ψ ↦ ι.toRingHom (ψ g)) (fun χ ↦ χ g)
      (fun ψ ↦ (addCharSplittingEquivAlgClosure_apply K G hchar ψ g).symm)
  rw [hsum, sum_addChar_eq_ite K hchar g]
  split_ifs with hg <;> simp

private lemma instIsGaloisSplittingField (K G : Type*) [Field K] [Fintype G]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    IsGalois K (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])) := by
  have hNK : (Fintype.card G : K) ≠ 0 :=
    fun h ↦ hchar ((CharP.cast_eq_zero_iff K (ringChar K) (Fintype.card G)).mp h)
  exact IsGalois.of_separable_splitting_field
    (by simpa using Polynomial.separable_X_pow_sub_C (1 : K) hNK one_ne_zero)

private lemma adjoin_galoisActChar_le {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (σ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
      Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    IntermediateField.adjoin K (Set.range (galoisActChar σ ψ : G → _)) ≤
      IntermediateField.adjoin K (Set.range (ψ : G → _)) := by
  let N := Fintype.card G
  let M := Polynomial.SplittingField (X ^ N - 1 : K[X])
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity N M)
  let u : M := ((ζ₀ : Mˣ) : M)
  have huN : u ^ N = 1 := (mem_rootsOfUnity' N (ζ₀ : Mˣ)).mp ζ₀.2
  obtain ⟨a, ha⟩ := hζ₀ (rootsOfUnity.mkOfPowEq (σ u) (by rw [← map_pow, huN, map_one]))
  have hσu_eq : σ u = u ^ a := by
    simpa [u, rootsOfUnity.coe_pow] using
      (congrArg (fun x : rootsOfUnity N M ↦ ((x : Mˣ) : M)) ha).symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := hζ₀ (rootsOfUnity.mkOfPowEq (ψ g) (addChar_apply_pow_card_eq_one ψ g))
  have hψg_eq : ψ g = u ^ k := by
    simpa [u, rootsOfUnity.coe_pow] using
      (congrArg (fun x : rootsOfUnity N M ↦ ((x : Mˣ) : M)) hk).symm
  have hpow_eq : galoisActChar σ ψ g = (ψ g) ^ a := by
    rw [galoisActChar_apply, hψg_eq, map_pow, hσu_eq, ← pow_mul, mul_comm, pow_mul]
  rw [hpow_eq]
  exact pow_mem (IntermediateField.subset_adjoin K (Set.range (ψ : G → M)) ⟨g, rfl⟩) a

private lemma adjoin_galoisActChar_eq {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (σ : Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]) ≃ₐ[K]
      Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))
    (ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))) :
    IntermediateField.adjoin K (Set.range (galoisActChar σ ψ : G → _)) =
      IntermediateField.adjoin K (Set.range (ψ : G → _)) := by
  refine le_antisymm (adjoin_galoisActChar_le σ ψ) ?_
  have hback : galoisActChar σ.symm (galoisActChar σ ψ) = ψ := by ext g; simp
  conv_lhs => rw [← hback]
  exact adjoin_galoisActChar_le σ.symm (galoisActChar σ ψ)

private lemma nonempty_of_mem_orbitCharPartition {K G : Type*} [Field K] [AddCommGroup G]
    [Fintype G]
    {𝒪 : Finset (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])))}
    (h𝒪 : 𝒪 ∈ orbitCharPartition K G) : 𝒪.Nonempty := by
  obtain ⟨ψ, rfl⟩ := (mem_orbitCharPartition_iff K G 𝒪).mp h𝒪
  exact ⟨ψ, (mem_charGaloisOrbit_iff K G ψ ψ).mpr ⟨AlgEquiv.refl, galoisActChar_one ψ⟩⟩

/-- For any character $\psi \in \mathcal{O}$ in a Galois orbit $\mathcal{O}$, the orbit field
`orbitCharField K G 𝒪` equals $K(\psi(g) : g \in G)$. -/
theorem orbitCharField_eq_adjoin_of_mem {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {𝒪 : Finset (AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])))}
    (h𝒪 : 𝒪 ∈ orbitCharPartition K G)
    {ψ : AddChar G (Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X]))}
    (hψ : ψ ∈ 𝒪) :
    orbitCharField K G 𝒪 = IntermediateField.adjoin K (Set.range (ψ : G → _)) := by
  classical
  have hne : 𝒪.Nonempty := nonempty_of_mem_orbitCharPartition h𝒪
  obtain ⟨ψ₀, rfl⟩ := (mem_orbitCharPartition_iff K G 𝒪).mp h𝒪
  rw [orbitCharField, dite_eq_left hne]
  obtain ⟨σ₁, hσ₁⟩ := (mem_charGaloisOrbit_iff K G ψ₀ hne.choose).mp hne.choose_spec
  obtain ⟨σ₂, hσ₂⟩ := (mem_charGaloisOrbit_iff K G ψ₀ ψ).mp hψ
  rw [← hσ₁, ← hσ₂, adjoin_galoisActChar_eq σ₁ ψ₀, adjoin_galoisActChar_eq σ₂ ψ₀]

/-- Proposition 19.1 (`\label{prop:groupalg}`): when $\mathrm{char}(K) \nmid |G|$, the dimension
over $K$ of each character-orbit field $L_{\mathcal{O}}$ equals $|\mathcal{O}|$. -/
theorem finrank_orbitCharField_eq_card (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (𝒪 : orbitCharPartition K G) :
    Module.finrank K (orbitCharField K G 𝒪.1) = 𝒪.1.card := by
  classical
  let N := Fintype.card G
  let M := Polynomial.SplittingField (X ^ N - 1 : K[X])
  have hGalois : IsGalois K M := instIsGaloisSplittingField K G hchar
  have hFin : FiniteDimensional K M :=
    Polynomial.IsSplittingField.finiteDimensional M (X ^ N - 1 : K[X])
  obtain ⟨ψ₀, hψ₀_mem⟩ := nonempty_of_mem_orbitCharPartition 𝒪.2
  have h𝒪_eq : 𝒪.1 = charGaloisOrbit K G ψ₀ := by
    obtain ⟨ψ₁, hψ₁⟩ := (mem_orbitCharPartition_iff K G 𝒪.1).mp 𝒪.2
    rw [← hψ₁] at hψ₀_mem ⊢
    obtain ⟨σ₀, hσ₀⟩ := (mem_charGaloisOrbit_iff K G ψ₁ ψ₀).mp hψ₀_mem
    ext χ
    rw [mem_charGaloisOrbit_iff, mem_charGaloisOrbit_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ * σ₀⁻¹, by
        rw [← hσ₀, ← galoisActChar_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
    · rintro ⟨σ, rfl⟩; exact ⟨σ * σ₀, by rw [galoisActChar_mul, hσ₀]⟩
  have hL_eq : orbitCharField K G 𝒪.1 = IntermediateField.adjoin K (Set.range (ψ₀ : G → _)) :=
    orbitCharField_eq_adjoin_of_mem 𝒪.2 hψ₀_mem
  let L := orbitCharField K G 𝒪.1
  let instMA : MulAction (M ≃ₐ[K] M) (AddChar G M) :=
    { smul := galoisActChar, one_smul := galoisActChar_one, mul_smul := galoisActChar_mul }
  have hstab_eq : MulAction.stabilizer (M ≃ₐ[K] M) ψ₀ = L.fixingSubgroup := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
    change galoisActChar σ ψ₀ = ψ₀ ↔ ∀ x ∈ L, σ x = x
    constructor
    · intro hstab x hx
      dsimp [L] at hx
      rw [hL_eq] at hx
      let fixed : IntermediateField K M :=
        { carrier := { y : M | σ y = y }
          mul_mem' := fun {a b} ha hb ↦ by change σ (a * b) = a * b; rw [map_mul, ha, hb]
          one_mem' := map_one σ
          add_mem' := fun {a b} ha hb ↦ by change σ (a + b) = a + b; rw [map_add, ha, hb]
          zero_mem' := map_zero σ
          algebraMap_mem' := fun c ↦ by
            change σ (algebraMap K M c) = algebraMap K M c; exact AlgEquiv.commutes σ c
          inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
      have hle : IntermediateField.adjoin K (Set.range (ψ₀ : G → M)) ≤ fixed :=
        IntermediateField.adjoin_le_iff.mpr fun _ ⟨g, hg⟩ ↦ hg ▸ DFunLike.congr_fun hstab g
      exact hle hx
    · intro hfix; ext g
      exact hfix (ψ₀ g) (by
        dsimp [L]; rw [hL_eq]
        exact IntermediateField.subset_adjoin K (Set.range (ψ₀ : G → M)) ⟨g, rfl⟩)
  have horb_equiv : MulAction.orbit (M ≃ₐ[K] M) ψ₀ ≃ 𝒪.1 :=
    { toFun := fun ⟨χ, hχ⟩ ↦
        ⟨χ, by rw [h𝒪_eq, mem_charGaloisOrbit_iff]; exact MulAction.mem_orbit_iff.mp hχ⟩
      invFun := fun ⟨χ, hχ⟩ ↦
        ⟨χ, by rw [h𝒪_eq, mem_charGaloisOrbit_iff] at hχ; exact MulAction.mem_orbit_iff.mpr hχ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let instOrb : Fintype (MulAction.orbit (M ≃ₐ[K] M) ψ₀) := Fintype.ofFinite _
  let instStab : Fintype (MulAction.stabilizer (M ≃ₐ[K] M) ψ₀) := Fintype.ofFinite _
  let instGal : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
  have hprod := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (M ≃ₐ[K] M) (AddChar G M) _ instMA ψ₀ instGal instOrb instStab
  have hcard_orb : @Fintype.card _ instOrb = 𝒪.1.card := by
    rw [@Fintype.card_congr _ _ instOrb _ horb_equiv, Fintype.card_coe]
  have hcard_stab : @Fintype.card _ instStab = Module.finrank L M := by
    rw [← @Nat.card_eq_fintype_card _ instStab, hstab_eq,
      IsGalois.card_fixingSubgroup_eq_finrank]
  have hcard_gal : @Fintype.card _ instGal = Module.finrank K M := by
    rw [← @Nat.card_eq_fintype_card _ instGal, IsGalois.card_aut_eq_finrank]
  rw [hcard_orb, hcard_stab, hcard_gal] at hprod
  exact Nat.mul_right_cancel Module.finrank_pos
    ((Module.finrank_mul_finrank K L M).trans hprod.symm)

private lemma orbitCharPartition_card_sum (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    (∑ 𝒪 : orbitCharPartition K G, 𝒪.1.card) = Fintype.card G := by
  classical
  let M := Polynomial.SplittingField (X ^ Fintype.card G - 1 : K[X])
  have hdisj : (orbitCharPartition K G : Set (Finset (AddChar G M))).PairwiseDisjoint id := by
    intro 𝒪₁ h𝒪₁ 𝒪₂ h𝒪₂ hne
    rw [Finset.mem_coe, mem_orbitCharPartition_iff] at h𝒪₁ h𝒪₂
    obtain ⟨ψ₁, rfl⟩ := h𝒪₁; obtain ⟨ψ₂, rfl⟩ := h𝒪₂
    dsimp [Function.onFun, id]; rw [Finset.disjoint_left]
    intro χ hχ₁ hχ₂
    obtain ⟨σ₁, rfl⟩ := (mem_charGaloisOrbit_iff K G ψ₁ χ).mp hχ₁
    obtain ⟨σ₂, hσ₂⟩ := (mem_charGaloisOrbit_iff K G ψ₂ (galoisActChar σ₁ ψ₁)).mp hχ₂
    apply hne; ext φ; rw [mem_charGaloisOrbit_iff, mem_charGaloisOrbit_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * (σ₁⁻¹ * σ₂), by
        rw [galoisActChar_mul, galoisActChar_mul, hσ₂, ← galoisActChar_mul σ₁⁻¹ σ₁,
          inv_mul_cancel, galoisActChar_one]⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * (σ₂⁻¹ * σ₁), by
        rw [galoisActChar_mul, galoisActChar_mul, ← hσ₂, ← galoisActChar_mul σ₂⁻¹ σ₂,
          inv_mul_cancel, galoisActChar_one]⟩
  have hunion : (orbitCharPartition K G).biUnion id = Finset.univ := by
    ext χ
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨charGaloisOrbit K G χ, (mem_orbitCharPartition_iff K G _).mpr ⟨χ, rfl⟩,
      (mem_charGaloisOrbit_iff K G χ χ).mpr ⟨AlgEquiv.refl, galoisActChar_one χ⟩⟩
  rw [Finset.sum_coe_sort (orbitCharPartition K G) Finset.card]
  change (∑ u ∈ orbitCharPartition K G, (id u).card) = Fintype.card G
  rw [← Finset.card_biUnion (s := orbitCharPartition K G) hdisj, hunion, Finset.card_univ]
  exact addChar_card_splittingField K G hchar

/-- Proposition 19.1 (`\label{prop:groupalg}`, full Wedderburn decomposition of $K[G]$):
for any finite abelian group $G$ and field $K$ with $\mathrm{char}(K) \nmid |G|$,
$$K[G] \;\simeq_a[K]\; \prod_{\mathcal{O} \in \widehat{G}/\mathrm{Gal}(M/K)} L_{\mathcal{O}},$$
where $M = \mathrm{SplittingField}(X^{|G|} - 1)$ and $L_{\mathcal{O}} = K(\psi(g) : g \in G)$. -/
noncomputable def addMonoidAlgebraEquivPiOrbitField (K G : Type*) [Field K] [AddCommGroup G]
    [Fintype G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    AddMonoidAlgebra K G ≃ₐ[K] ∀ 𝒪 : orbitCharPartition K G, orbitCharField K G 𝒪.1 := by
  classical
  let N := Fintype.card G
  let M := Polynomial.SplittingField (X ^ N - 1 : K[X])
  have hrep : ∀ 𝒪 : orbitCharPartition K G,
      ∃ ψ : AddChar G M, ψ ∈ 𝒪.1 ∧
        orbitCharField K G 𝒪.1 = IntermediateField.adjoin K (Set.range (ψ : G → M)) := by
    intro 𝒪; obtain ⟨ψ, hψ⟩ := nonempty_of_mem_orbitCharPartition 𝒪.2
    exact ⟨ψ, hψ, orbitCharField_eq_adjoin_of_mem 𝒪.2 hψ⟩
  let rep (𝒪 : orbitCharPartition K G) : AddChar G M := (hrep 𝒪).choose
  have hrep_mem : ∀ 𝒪, rep 𝒪 ∈ 𝒪.1 := fun 𝒪 ↦ (hrep 𝒪).choose_spec.1
  have hrep_field : ∀ 𝒪, orbitCharField K G 𝒪.1 =
      IntermediateField.adjoin K (Set.range (rep 𝒪 : G → M)) :=
    fun 𝒪 ↦ (hrep 𝒪).choose_spec.2
  let compHom (𝒪 : orbitCharPartition K G) :
      AddMonoidAlgebra K G →ₐ[K] orbitCharField K G 𝒪.1 :=
    AddMonoidAlgebra.lift K (orbitCharField K G 𝒪.1) G
      { toFun := fun x ↦ ⟨rep 𝒪 x.toAdd, by
          rw [hrep_field 𝒪]
          exact IntermediateField.subset_adjoin K (Set.range (rep 𝒪 : G → M)) ⟨x.toAdd, rfl⟩⟩
        map_one' := Subtype.ext (AddChar.map_zero_eq_one _)
        map_mul' := fun x y ↦ Subtype.ext (AddChar.map_add_eq_mul _ _ _) }
  let Φ : AddMonoidAlgebra K G →ₐ[K] ∀ 𝒪 : orbitCharPartition K G, orbitCharField K G 𝒪.1 :=
    AlgHom.pi compHom
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hvanish : ∀ ψ : AddChar G M, ∑ g : G, algebraMap K M (x.coeff g) * ψ g = 0 := by
      intro ψ
      let 𝒪 : orbitCharPartition K G :=
        ⟨charGaloisOrbit K G ψ, (mem_orbitCharPartition_iff K G _).mpr ⟨ψ, rfl⟩⟩
      obtain ⟨σ, hσ⟩ := (mem_charGaloisOrbit_iff K G ψ (rep 𝒪)).mp (hrep_mem 𝒪)
      have hxM : ((compHom 𝒪 x : orbitCharField K G 𝒪.1) : M) = 0 :=
        congrArg Subtype.val (congrFun hx 𝒪)
      have hsum_rep : ((compHom 𝒪 x : orbitCharField K G 𝒪.1) : M) =
          ∑ g : G, algebraMap K M (x.coeff g) * rep 𝒪 g := by
        dsimp [compHom]
        rw [AddMonoidAlgebra.lift_apply, Finsupp.sum]
        change (orbitCharField K G 𝒪.1).val (∑ a ∈ x.coeff.support, _) = _
        rw [map_sum, ← Finset.sum_subset (Finset.subset_univ x.coeff.support)]
        · refine Finset.sum_congr rfl fun g _ ↦ ?_
          change (orbitCharField K G 𝒪.1).val (x.coeff g • (⟨rep 𝒪 g, _⟩ :
            orbitCharField K G 𝒪.1)) = algebraMap K M (x.coeff g) * rep 𝒪 g
          rw [Algebra.smul_def, map_mul]; rfl
        · intro g _ hg; simp [Finsupp.notMem_support_iff.mp hg]
      rw [hsum_rep] at hxM
      have hσ_app := congrArg σ.symm hxM
      rw [map_zero, map_sum] at hσ_app
      refine Eq.trans (Finset.sum_congr rfl fun g _ ↦ ?_) hσ_app
      rw [map_mul, AlgEquiv.commutes]
      congr 1
      have hσg := DFunLike.congr_fun hσ g
      rw [galoisActChar_apply] at hσg
      rw [← hσg, AlgEquiv.symm_apply_apply]
    apply AddMonoidAlgebra.ext; ext h
    have hsum_h :
        (∑ ψ : AddChar G M, ψ (-h) * ∑ g : G, algebraMap K M (x.coeff g) * ψ g) = 0 := by
      simp [hvanish]
    have hswap : (∑ ψ : AddChar G M, ψ (-h) * ∑ g : G, algebraMap K M (x.coeff g) * ψ g) =
        ∑ g : G, algebraMap K M (x.coeff g) * ∑ ψ : AddChar G M, ψ (g - h) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [show g - h = g + -h from sub_eq_add_neg g h, AddChar.map_add_eq_mul]; ring
    rw [hswap] at hsum_h
    have hev : (∑ g : G, algebraMap K M (x.coeff g) * ∑ ψ : AddChar G M, ψ (g - h)) =
        algebraMap K M (x.coeff h) * (Fintype.card G : M) := by
      rw [Finset.sum_eq_single h]
      · rw [sub_self, sum_addChar_splittingField_eq_ite K hchar 0]; simp
      · intro g _ hg; rw [sum_addChar_splittingField_eq_ite K hchar (g - h)]
        simp [sub_eq_zero.not.mpr hg]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hev, mul_eq_zero] at hsum_h
    rcases hsum_h with hx0 | hN0
    · exact (RingHom.injective (algebraMap K M)) (hx0.trans (map_zero _).symm)
    · exfalso
      have hNK : (Fintype.card G : K) ≠ 0 :=
        fun h0 ↦ hchar ((CharP.cast_eq_zero_iff K (ringChar K) (Fintype.card G)).mp h0)
      rw [← map_natCast (algebraMap K M)] at hN0
      exact hNK ((RingHom.injective (algebraMap K M)) (hN0.trans (map_zero _).symm))
  have hfin_lhs : Module.finrank K (AddMonoidAlgebra K G) = Fintype.card G := by
    rw [(groupAlgebraToBoseMesnerAlgEquiv K G).toLinearEquiv.finrank_eq,
      finrank_boseMesnerAlgebra]
  have hfin_rhs : Module.finrank K (∀ 𝒪 : orbitCharPartition K G, orbitCharField K G 𝒪.1) =
      Fintype.card G := by
    have hGalois : IsGalois K M := instIsGaloisSplittingField K G hchar
    have hFinM : FiniteDimensional K M :=
      Polynomial.IsSplittingField.finiteDimensional M (X ^ N - 1 : K[X])
    have : ∀ 𝒪 : orbitCharPartition K G, FiniteDimensional K (orbitCharField K G 𝒪.1) :=
      fun 𝒪 ↦ FiniteDimensional.left K (orbitCharField K G 𝒪.1) M
    rw [Module.finrank_pi_fintype]
    calc
      ∑ 𝒪 : orbitCharPartition K G, Module.finrank K (orbitCharField K G 𝒪.1)
          = ∑ 𝒪 : orbitCharPartition K G, 𝒪.1.card :=
        Finset.sum_congr rfl fun 𝒪 _ ↦ finrank_orbitCharField_eq_card K G hchar 𝒪
      _ = Fintype.card G := orbitCharPartition_card_sum K G hchar
  have : Module.Finite K (AddMonoidAlgebra K G) :=
    Module.Finite.equiv (groupAlgebraToBoseMesnerAlgEquiv K G).symm.toLinearEquiv
  exact AlgEquiv.ofBijective Φ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap)
      (hfin_lhs.trans hfin_rhs.symm)).mp hinj⟩

/-- Proposition 19.1 (rational subfield containment): over $K = \mathbb{Q}$, every orbit field
$L_{\mathcal{O}}$ embeds as a $\mathbb{Q}$-algebra into $\mathbb{Q}(\zeta_{|G|})$. -/
theorem orbitCharField_le_cyclotomic_rat (G : Type*) [AddCommGroup G] [Fintype G]
    (𝒪 : orbitCharPartition ℚ G) :
    ∃ f : orbitCharField ℚ G 𝒪.1 →ₐ[ℚ] CyclotomicField (Fintype.card G) ℚ,
      Function.Injective f := by
  let N := Fintype.card G
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    @CyclotomicField.isCyclotomicExtension N inferInstance ℚ _ _
  have : (X ^ N - 1 : ℚ[X]).IsSplittingField ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one N ℚ (CyclotomicField N ℚ)
  let e := (Polynomial.IsSplittingField.algEquiv (CyclotomicField N ℚ) (X ^ N - 1 : ℚ[X])).symm
  let f : orbitCharField ℚ G 𝒪.1 →ₐ[ℚ] CyclotomicField N ℚ :=
    e.toAlgHom.comp (orbitCharField ℚ G 𝒪.1).val
  exact ⟨f, RingHom.injective f.toRingHom⟩

/-- Example 19.5: for $C_7 = \mathrm{Cay}(\mathbb{Z}/7\mathbb{Z}, \{1, -1\})$,
$\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(C_7) = 4 < 7 = \dim_{\mathbb{Q}} \mathcal{M}$, and
hence $\mathcal{A}_{\mathbb{Q}}(C_7) \subsetneq \mathcal{M}$. -/
theorem example_C7_lt_boseMesner :
    let G := ZMod 7
    let S := cyclicConnectionSet 7
    Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) = 4 ∧
      4 < 7 ∧
      Module.finrank ℚ (boseMesnerAlgebra ℚ G) = 7 ∧
      spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)) < boseMesnerAlgebra ℚ G := by
  intro G S
  have hS : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_cyclicConnectionSet (by decide)
  refine ⟨?_, by decide, ?_, ?_⟩
  · simpa [G, S] using finrank_spectralAlgebra_cyclic 7 (by decide)
  · rw [finrank_boseMesnerAlgebra, ZMod.card]
  · exact (spectralAlgebra_lt_boseMesnerAlgebra_of_three_le_card ℚ S hS (by decide)).2

end GroupAlgebraWedderburn

/-! ### Section 22: Discriminant, $Q_2$ Index, and Cyclotomic Integral Orders -/

section IntegralOrders

private lemma matrix_map_pow_int_rat {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℤ) (k : ℕ) :
    (M.map (Int.castRingHom ℚ)) ^ k = (M ^ k).map (Int.castRingHom ℚ) := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih => rw [pow_succ, ih, pow_succ]; ext i j; simp [Matrix.mul_apply]

private lemma map_algebraMap_int_rat {V : Type*} [Fintype V] [DecidableEq V] (r : ℤ) :
    (algebraMap ℤ (Matrix V V ℤ) r).map (Int.castRingHom ℚ) =
      algebraMap ℚ (Matrix V V ℚ) (r : ℚ) := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Membership of the rational cast of an integral spectral matrix in `spectralAlgebra ℚ`. -/
lemma mem_spectralAlgebra_map_int_rat {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj]
    (M : integralSpectralAlgebra S) :
    (M : Matrix G G ℤ).map (Int.castRingHom ℚ) ∈
      spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)) := by
  have hA_map : ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ).map (Int.castRingHom ℚ) =
      (SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  refine Algebra.adjoin_induction
    (p := fun X _ ↦ X.map (Int.castRingHom ℚ) ∈
      spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)))
    ?_ ?_ ?_ ?_ M.2
  · rintro _ rfl; rw [hA_map]; exact Algebra.subset_adjoin rfl
  · intro r; rw [map_algebraMap_int_rat]; exact Subalgebra.algebraMap_mem _ (r : ℚ)
  · intro x y _ _ hx hy
    have hadd : (x + y).map (Int.castRingHom ℚ) =
        x.map (Int.castRingHom ℚ) + y.map (Int.castRingHom ℚ) := by ext i j; simp
    rw [hadd]; exact add_mem hx hy
  · intro x y _ _ hx hy
    have hmul : (x * y).map (Int.castRingHom ℚ) =
        x.map (Int.castRingHom ℚ) * y.map (Int.castRingHom ℚ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul]; exact mul_mem hx hy

/-- Canonical $\mathbb{Z}$-algebra embedding
$\mathcal{A}_{\mathbb{Z}}(\mathrm{Cay}(G, S)) \hookrightarrow
\mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(G, S))$. -/
@[expose] noncomputable def integralToRationalAlgHom {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    integralSpectralAlgebra S →ₐ[ℤ]
      spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)) where
  toFun M := ⟨(M : Matrix G G ℤ).map (Int.castRingHom ℚ), mem_spectralAlgebra_map_int_rat S M⟩
  map_one' := Subtype.ext (by ext i j; simp [Matrix.one_apply])
  map_mul' x y := Subtype.ext (by ext i j; simp [Matrix.mul_apply])
  map_zero' := Subtype.ext (by ext i j; simp)
  map_add' x y := Subtype.ext (by ext i j; simp)
  commutes' r := Subtype.ext (by
    change (algebraMap ℤ (Matrix G G ℤ) r).map (Int.castRingHom ℚ) =
      algebraMap ℚ (Matrix G G ℚ) (r : ℚ)
    exact map_algebraMap_int_rat r)

/-- Entry evaluation of `integralToRationalAlgHom`. -/
@[simp]
lemma coe_integralToRationalAlgHom_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj]
    (M : integralSpectralAlgebra S) :
    ((integralToRationalAlgHom S M : spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) :
      Matrix G G ℚ) = (M : Matrix G G ℤ).map (Int.castRingHom ℚ) :=
  rfl

/-- Injectivity of `integralToRationalAlgHom`. -/
lemma integralToRationalAlgHom_injective {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Function.Injective (integralToRationalAlgHom S) := by
  intro x y hxy; apply Subtype.ext; ext i j
  exact Int.cast_injective (congr_fun (congr_fun (congrArg Subtype.val hxy) i) j)

/-- Commutativity of `integralSpectralAlgebra S`. -/
instance instCommRingIntegralSpectralAlgebra {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    CommRing (integralSpectralAlgebra S) :=
  { (inferInstance : Ring (integralSpectralAlgebra S)) with
    mul_comm := fun a b ↦ (integralToRationalAlgHom_injective S) (by
      rw [map_mul, map_mul, mul_comm]) }

private lemma trace_eq_trace_of_ringHom_basis {R S A B : Type*} {κ : Type*} [Finite κ]
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] (φ : R →+* S) (f : A →+* B)
    (bA : Module.Basis κ R A) (bB : Module.Basis κ S B)
    (hf_basis : ∀ i, f (bA i) = bB i)
    (hf_smul : ∀ (r : R) (a : A), f (r • a) = φ r • f a) (x : A) :
    φ (Algebra.trace R A x) = Algebra.trace S B (f x) := by
  classical
  have := Fintype.ofFinite κ
  rw [Algebra.trace_eq_matrix_trace bA x, Algebra.trace_eq_matrix_trace bB (f x),
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  have hx' : f x * bB i = ∑ k : κ, φ ((bA.repr (x * bA i)) k) • bB k := by
    rw [← hf_basis i, ← map_mul]
    conv_lhs => rw [← bA.sum_repr (x * bA i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hf_smul, hf_basis]
  have hrepr := congrArg (Finsupp.applyAddHom i) (bB.repr.congr_arg hx')
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.applyAddHom_apply,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
  exact hrepr.symm

/-- Proposition 22.1 (`\label{prop:integral}`): the discriminant of the integral spectral algebra
$\mathcal{A}_{\mathbb{Z}}(\mathrm{Cay}(G, S))$ with respect to its $\mathbb{Z}$-basis
$\{I, A, \ldots, A^{r-1}\}$ equals the discriminant of the rational minimal polynomial
$m_{G, S, \mathbb{Q}}$. -/
theorem discr_integralSpectralAlgebraBasis {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    ((Algebra.discr ℤ (integralSpectralAlgebraBasis S) : ℤ) : ℚ) =
      (minpoly ℚ ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ)).discr := by
  classical
  let A_Q := (SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ
  let m : ℚ[X] := minpoly ℚ A_Q
  let r := Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)))
  have hm_int : IsIntegral ℚ A_Q := Algebra.IsIntegral.isIntegral A_Q
  have hm_mon : m.Monic := minpoly.monic hm_int
  have hm_ne : m ≠ 0 := minpoly.ne_zero hm_int
  have hr_eq : r = m.natDegree :=
    finrank_spectralAlgebra_eq_natDegree_minpoly ℚ (SimpleGraph.addCayley (S : Set G))
  let pbQ := AdjoinRoot.powerBasis hm_ne
  have hpbQ_dim : pbQ.dim = m.natDegree := AdjoinRoot.powerBasis_dim hm_ne
  let eQ_hom : AdjoinRoot m →ₐ[ℚ] spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)) :=
    AdjoinRoot.liftAlgHom m (Algebra.ofId ℚ _) ⟨A_Q, Algebra.subset_adjoin rfl⟩ (by
      rw [Algebra.toRingHom_ofId, ← Polynomial.aeval_def]
      apply Subtype.ext
      change (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))).val
        (Polynomial.aeval ⟨A_Q, Algebra.subset_adjoin rfl⟩ m) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval ℚ A_Q)
  have heQ_inj : Function.Injective eQ_hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.liftAlgHom_mk] at hx
    have haev : Polynomial.aeval A_Q g = 0 := by
      rw [Algebra.toRingHom_ofId, ← Polynomial.aeval_def] at hx
      have hx' := congrArg (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))).val hx
      rwa [← Polynomial.aeval_algHom_apply, map_zero] at hx'
    exact AdjoinRoot.mk_eq_zero.mpr (minpoly.dvd ℚ A_Q haev)
  have : Module.Finite ℚ (AdjoinRoot m) := pbQ.finite
  have hfin_adj : Module.finrank ℚ (AdjoinRoot m) = r := by rw [pbQ.finrank, hpbQ_dim, hr_eq]
  let eQ : AdjoinRoot m ≃ₐ[ℚ] spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)) :=
    AlgEquiv.ofBijective eQ_hom ⟨heQ_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := eQ_hom.toLinearMap)
        hfin_adj).mp heQ_inj⟩
  let eIdx : Fin pbQ.dim ≃ Fin r := finCongr (hpbQ_dim.trans hr_eq.symm)
  let bQ : Module.Basis (Fin r) ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) :=
    (pbQ.basis.map eQ.toLinearEquiv).reindex eIdx
  have hbQ_apply : ∀ i : Fin r, (bQ i : Matrix G G ℚ) = A_Q ^ (i : ℕ) := by
    intro i
    have h1 : bQ i = eQ_hom (AdjoinRoot.root m ^ (i : ℕ)) := by
      have hi : pbQ.basis (eIdx.symm i) = AdjoinRoot.root m ^ (i : ℕ) := by
        rw [pbQ.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl
      simp only [bQ, Module.Basis.reindex_apply, Module.Basis.map_apply,
        AlgEquiv.toLinearEquiv_apply]
      rw [hi]; rfl
    have h2 : eQ_hom (AdjoinRoot.root m) = ⟨A_Q, Algebra.subset_adjoin rfl⟩ :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [h1, map_pow, h2]; rfl
  let ιZQ := integralToRationalAlgHom S
  have hZQ_basis : ∀ i : Fin r, ιZQ (integralSpectralAlgebraBasis S i) = bQ i := by
    intro i; apply Subtype.ext
    rw [hbQ_apply i, coe_integralToRationalAlgHom_apply, integralSpectralAlgebraBasis_apply,
      ← matrix_map_pow_int_rat]
    congr 1; ext u v; simp [A_Q, SimpleGraph.adjMatrix_apply]
  have hdiscr_ZQ : ((Algebra.discr ℤ (integralSpectralAlgebraBasis S) : ℤ) : ℚ) =
      Algebra.discr ℚ bQ := by
    change (Int.castRingHom ℚ) (Algebra.discr ℤ (integralSpectralAlgebraBasis S)) =
      Algebra.discr ℚ bQ
    rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply]
    have htr := trace_eq_trace_of_ringHom_basis (Int.castRingHom ℚ) ιZQ.toRingHom
      (integralSpectralAlgebraBasis S) bQ hZQ_basis
      (fun n a ↦ by rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def]; simp)
      (integralSpectralAlgebraBasis S i * integralSpectralAlgebraBasis S j)
    simpa [hZQ_basis i, hZQ_basis j] using htr
  rw [hdiscr_ZQ]
  have hdiscr_bQ : Algebra.discr ℚ bQ = Algebra.discr ℚ pbQ.basis := by
    have h1 := Algebra.discr_eq_discr_of_algEquiv (pbQ.basis : Fin pbQ.dim → _) eQ
    have h2 : (bQ : Fin r → _) = ⇑(pbQ.basis.map eQ.toLinearEquiv) ∘ eIdx.symm :=
      funext fun i ↦ by simp [bQ, Module.Basis.reindex_apply]
    have h3 : ⇑(pbQ.basis.map eQ.toLinearEquiv) = (eQ ∘ pbQ.basis) :=
      funext fun i ↦ by simp [Module.Basis.map_apply]
    rw [h2, Algebra.discr_reindex ℚ (pbQ.basis.map eQ.toLinearEquiv) eIdx, h3]; exact h1.symm
  rw [hdiscr_bQ]
  let iQC : ℚ →+* ℂ := algebraMap ℚ ℂ
  let mC : ℂ[X] := m.map iQC
  have hmC_mon : mC.Monic := hm_mon.map iQC
  have hmC_ne : mC ≠ 0 := hmC_mon.ne_zero
  have hmC_deg : mC.natDegree = m.natDegree := hm_mon.natDegree_map iQC
  let pbC := AdjoinRoot.powerBasis hmC_ne
  let fQC : AdjoinRoot m →+* AdjoinRoot mC :=
    AdjoinRoot.lift ((AdjoinRoot.of mC).comp iQC) (AdjoinRoot.root mC)
      (by rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root mC)
  let eCIdx : Fin pbC.dim ≃ Fin m.natDegree :=
    finCongr ((AdjoinRoot.powerBasis_dim hmC_ne).trans hmC_deg)
  let bC' : Module.Basis (Fin m.natDegree) ℂ (AdjoinRoot mC) := pbC.basis.reindex eCIdx
  have hfQC_basis : ∀ j : Fin pbQ.dim, fQC (pbQ.basis j) = bC' (finCongr hpbQ_dim j) := by
    intro j
    have hQ : pbQ.basis j = AdjoinRoot.root m ^ (j : ℕ) := by
      rw [pbQ.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    have hC : bC' (finCongr hpbQ_dim j) = AdjoinRoot.root mC ^ (j : ℕ) := by
      rw [Module.Basis.reindex_apply, pbC.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl
    rw [hQ, hC, map_pow, AdjoinRoot.lift_root]
  let bC : Module.Basis (Fin pbQ.dim) ℂ (AdjoinRoot mC) := bC'.reindex (finCongr hpbQ_dim).symm
  have hbC_apply : ∀ l : Fin pbQ.dim, bC l = bC' (finCongr hpbQ_dim l) := fun l ↦ by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  have hdiscr_QC : iQC (Algebra.discr ℚ pbQ.basis) = Algebra.discr ℂ bC := by
    rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det iQC]
    congr 1; ext j k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply]
    have htr := trace_eq_trace_of_ringHom_basis iQC fQC pbQ.basis bC
      (fun l ↦ (hfQC_basis l).trans (hbC_apply l).symm)
      (fun q a ↦ by
        rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, AdjoinRoot.lift_of,
          RingHom.comp_apply, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def])
      (pbQ.basis j * pbQ.basis k)
    rwa [fQC.map_mul, (hfQC_basis j).trans (hbC_apply j).symm,
      (hfQC_basis k).trans (hbC_apply k).symm] at htr
  have hm_sq : Squarefree m := squarefree_minpoly_adjMatrix_addCayley ℚ hS (by simp)
  have hmC_sep : mC.Separable := (PerfectField.separable_iff_squarefree.mpr hm_sq).map
  have hmC_splits : mC.Splits := IsAlgClosed.splits mC
  have hmC_nodup : mC.roots.Nodup := nodup_roots hmC_sep
  have hmC_roots_card : mC.roots.toFinset.card = m.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hmC_nodup, splits_iff_card_roots.mp hmC_splits, hmC_deg]
  let eRoots : mC.roots.toFinset ≃ Fin m.natDegree :=
    mC.roots.toFinset.equivFinOfCardEq hmC_roots_card
  let rts : Fin m.natDegree → ℂ := fun k ↦ (eRoots.symm k).1
  have hrts_inj : Function.Injective rts := fun _ _ hab ↦ eRoots.symm.injective (Subtype.ext hab)
  have hmC_eq_prod : mC = ∏ k : Fin m.natDegree, (X - C (rts k)) := by
    rw [hmC_splits.eq_prod_roots_of_monic hmC_mon]
    have himg : Finset.univ.image rts = mC.roots.toFinset := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, rts]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eRoots.symm k).2,
        fun hz ↦ ⟨eRoots ⟨z, hz⟩, congrArg Subtype.val (eRoots.symm_apply_apply ⟨z, hz⟩)⟩⟩
    have hmset : mC.roots = Finset.univ.val.map rts := by
      rw [← Multiset.dedup_eq_self.mpr hmC_nodup, ← Multiset.toFinset_val, ← himg,
        Finset.image_val_of_injOn (fun a _ b _ h ↦ hrts_inj h)]
    rw [hmset, Multiset.map_map, ← Finset.prod_eq_multiset_prod]; rfl
  have hcop_X : Pairwise (Function.onFun IsCoprime fun k : Fin m.natDegree ↦ X - C (rts k)) :=
    fun _ _ hab ↦ Polynomial.pairwise_coprime_X_sub_C hrts_inj hab
  have heval_k : ∀ (p : ℂ[X]) (k : Fin m.natDegree),
      (Polynomial.eval₂ (algebraMap ℂ (Fin m.natDegree → ℂ)) rts p) k = p.eval (rts k) := by
    intro p k
    change Pi.evalRingHom (fun _ ↦ ℂ) k
      (Polynomial.eval₂ (algebraMap ℂ (Fin m.natDegree → ℂ)) rts p) = _
    rw [Polynomial.hom_eval₂]; rfl
  let eCRT_hom : AdjoinRoot mC →ₐ[ℂ] (Fin m.natDegree → ℂ) :=
    AdjoinRoot.liftAlgHom mC (Algebra.ofId ℂ _) rts (by
      ext k; rw [Algebra.toRingHom_ofId, heval_k, Pi.zero_apply]
      exact (mem_roots hmC_ne).mp (Multiset.mem_toFinset.mp (eRoots.symm k).2))
  have heCRT_inj : Function.Injective eCRT_hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx; obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    have hg_rt : ∀ k : Fin m.natDegree, (X - C (rts k)) ∣ g := fun k ↦ by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← heval_k g k]
      have hk := congrFun hx k; rwa [AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId] at hk
    have hmC_dvd : mC ∣ g := by
      rw [hmC_eq_prod]
      exact Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ hcop_X hab) fun k _ ↦ hg_rt k
    exact AdjoinRoot.mk_eq_zero.mpr hmC_dvd
  have : Module.Finite ℂ (AdjoinRoot mC) := pbC.finite
  have hfin_mC :
      Module.finrank ℂ (AdjoinRoot mC) = Module.finrank ℂ (Fin m.natDegree → ℂ) := by
    rw [pbC.finrank, AdjoinRoot.powerBasis_dim hmC_ne, hmC_deg, Module.finrank_pi,
      Fintype.card_fin]
  let eCRT : AdjoinRoot mC ≃ₐ[ℂ] (Fin m.natDegree → ℂ) :=
    AlgEquiv.ofBijective eCRT_hom ⟨heCRT_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := eCRT_hom.toLinearMap)
        hfin_mC).mp heCRT_inj⟩
  have heCRT_basis : ∀ (j k : Fin m.natDegree), eCRT (bC' j) k = (rts k) ^ (j : ℕ) := by
    intro j k
    have hC : bC' j = AdjoinRoot.root mC ^ (j : ℕ) := by
      rw [Module.Basis.reindex_apply, pbC.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl
    have hrt : eCRT (AdjoinRoot.root mC) = rts := by
      change eCRT_hom (AdjoinRoot.root mC) = rts; exact AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hC, map_pow, hrt]; rfl
  have hdiscr_bC : Algebra.discr ℂ bC = Algebra.discr ℂ bC' := by
    have h1 : (bC : Fin pbQ.dim → _) = bC' ∘ (finCongr hpbQ_dim) := funext hbC_apply
    rw [h1]; exact Algebra.discr_reindex ℂ bC' (finCongr hpbQ_dim).symm
  have hdiscr_CRT : Algebra.discr ℂ bC' =
      Algebra.discr ℂ (fun j k : Fin m.natDegree ↦ (rts k) ^ (j : ℕ)) := by
    rw [Algebra.discr_eq_discr_of_algEquiv bC' eCRT]
    congr 1; ext j k; exact heCRT_basis j k
  have htrace_pi : ∀ f : Fin m.natDegree → ℂ,
      Algebra.trace ℂ (Fin m.natDegree → ℂ) f = ∑ k : Fin m.natDegree, f k := by
    intro f; let bPi := Pi.basisFun ℂ (Fin m.natDegree)
    rw [Algebra.trace_eq_matrix_trace bPi f, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Pi.basisFun_repr]
    simp [bPi, Pi.basisFun_apply]
  have htraceMat_vand :
      Algebra.traceMatrix ℂ (fun j k : Fin m.natDegree ↦ (rts k) ^ (j : ℕ)) =
        (Matrix.vandermonde rts)ᵀ * Matrix.vandermonde rts := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, htrace_pi, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.vandermonde_apply]
  have hdiscr_val : Algebra.discr ℂ bC' = iQC m.discr := by
    rw [hdiscr_CRT, Algebra.discr_def, htraceMat_vand, Matrix.det_mul, Matrix.det_transpose,
      ← sq, Matrix.det_vandermonde, ← Finset.prod_pow, eq_comm, ← hm_mon.discr_map iQC]
    change mC.discr = _
    rw [hmC_eq_prod, Polynomial.discr_prod_X_sub_C]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ ↦ by ring
  exact RingHom.injective iQC (hdiscr_QC.trans (hdiscr_bC.trans hdiscr_val))

private lemma q2_set_sym :
    let G := Fin 2 → ZMod 2
    let S : Finset G := Finset.univ.image (fun i : Fin 2 ↦ Pi.single i (1 : ZMod 2))
    S = {Pi.single 0 1, Pi.single 1 1} ∧ IsSymmetricConnectionSet (S : Set G) := by
  intro G S
  have hS_eq : S = ({Pi.single 0 1, Pi.single 1 1} : Finset G) := by
    ext x; simp [S, Fin.exists_fin_two, eq_comm]
  refine ⟨hS_eq, ?_⟩
  rw [hS_eq]
  refine ⟨by decide, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_neg, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases x <;> decide

private lemma q2_minpoly :
    let G := Fin 2 → ZMod 2
    let S : Finset G := Finset.univ.image (fun i : Fin 2 ↦ Pi.single i (1 : ZMod 2))
    minpoly ℚ ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ) = X ^ 3 - 4 * X := by
  intro G S
  have hS_eq : S = ({Pi.single 0 1, Pi.single 1 1} : Finset G) := q2_set_sym.1
  have hA_eq : (SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ =
      (SimpleGraph.addCayley
        (({Pi.single 0 1, Pi.single 1 1} : Finset G) : Set G)).adjMatrix ℚ := by
    ext i j; simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.addCayley_adj, hS_eq]
  rw [hA_eq]; exact example_Q2_idempotents.1

/-- Example 22.2 (discriminant of $Q_2$): the discriminant of the integral spectral algebra
$\mathcal{A}_{\mathbb{Z}}(Q_2)$ is $256$. -/
theorem discr_integralSpectralAlgebra_Q2 :
    let G := Fin 2 → ZMod 2
    let S : Finset G := Finset.univ.image (fun i : Fin 2 ↦ Pi.single i (1 : ZMod 2))
    Algebra.discr ℤ (integralSpectralAlgebraBasis S) = 256 := by
  classical
  intro G S
  apply Int.cast_injective (α := ℚ)
  rw [discr_integralSpectralAlgebraBasis S q2_set_sym.2, q2_minpoly, discr_minpoly_Q2]
  norm_num

/-- Example 22.2 (index in the maximal order): the canonical spectral evaluation map
$\varphi : \mathcal{A}_{\mathbb{Z}}(Q_2) \hookrightarrow \mathbb{Z}^3$ sending $A_{Q_2} \mapsto
(2, 0, -2)$ is injective with additive index
$[\mathbb{Z}^3 : \varphi(\mathcal{A}_{\mathbb{Z}}(Q_2))] = 16$. -/
theorem index_integralSpectralAlgebra_Q2 :
    let G := Fin 2 → ZMod 2
    let S : Finset G := Finset.univ.image (fun i : Fin 2 ↦ Pi.single i (1 : ZMod 2))
    ∃ φ : integralSpectralAlgebra S →ₐ[ℤ] (Fin 3 → ℤ),
      Function.Injective φ ∧
      φ ⟨(SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ,
        adjMatrix_mem_integralSpectralAlgebra S⟩ = ![2, 0, -2] ∧
      (AddMonoidHom.range (φ : integralSpectralAlgebra S →+ (Fin 3 → ℤ))).index = 16 := by
  classical
  intro G S
  let A := (SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ
  let v₀ : G → ℤ := fun _ ↦ 1
  let v₁ : G → ℤ := fun g ↦ if g 0 = 0 then 1 else -1
  let v₂ : G → ℤ := fun g ↦ if g 0 = g 1 then 1 else -1
  let v : Fin 3 → G → ℤ := ![v₀, v₁, v₂]
  have hv_zero : ∀ k : Fin 3, v k 0 = 1 := fun k ↦ by fin_cases k <;> decide
  have hA_mulVec : A *ᵥ v 0 = (2 : ℤ) • v 0 ∧ A *ᵥ v 1 = (0 : ℤ) • v 1 ∧
      A *ᵥ v 2 = (-2 : ℤ) • v 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext g
      simp only [A, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
        SimpleGraph.addCayley_adj, Finset.mem_coe, Pi.smul_apply, smul_eq_mul, v, v₀, v₁, v₂]
      fin_cases g <;> decide
  have hM_eig : ∀ M : integralSpectralAlgebra S, ∀ k : Fin 3,
      M.1 *ᵥ v k = ((M.1 *ᵥ v k) 0) • v k := by
    intro M k
    refine Algebra.adjoin_induction
      (p := fun X _ ↦ X *ᵥ v k = ((X *ᵥ v k) 0) • v k)
      ?_ ?_ ?_ ?_ M.2
    · rintro _ rfl
      fin_cases k
      · change A *ᵥ v 0 = (A *ᵥ v 0) 0 • v 0; rw [hA_mulVec.1]; simp [hv_zero 0]
      · change A *ᵥ v 1 = (A *ᵥ v 1) 0 • v 1; rw [hA_mulVec.2.1]; simp
      · change A *ᵥ v 2 = (A *ᵥ v 2) 0 • v 2; rw [hA_mulVec.2.2]; simp [hv_zero 2]
    · intro r; ext g; simp [hv_zero k]
    · intro x y _ _ hx hy
      conv_lhs => rw [Matrix.add_mulVec, hx, hy]
      conv_rhs => rw [Matrix.add_mulVec, Pi.add_apply, add_smul]
    · intro x y _ _ hx hy
      have hxy : (x * y) *ᵥ v k = ((x *ᵥ v k) 0 * (y *ᵥ v k) 0) • v k := by
        conv_lhs => rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hx, smul_smul, mul_comm]
      conv_lhs => rw [hxy]
      conv_rhs => rw [hxy, Pi.smul_apply, smul_eq_mul, hv_zero k, mul_one]
  let φ : integralSpectralAlgebra S →ₐ[ℤ] (Fin 3 → ℤ) :=
    { toFun := fun M k ↦ (M.1 *ᵥ v k) 0
      map_one' := funext fun k ↦ by simp [hv_zero k]
      map_mul' := fun M N ↦ funext fun k ↦ by
        simp only [Subalgebra.coe_mul, Pi.mul_apply]
        conv_lhs =>
          rw [← Matrix.mulVec_mulVec, hM_eig N k, Matrix.mulVec_smul, hM_eig M k, smul_smul,
            Pi.smul_apply, smul_eq_mul, hv_zero k, mul_one, mul_comm]
      map_zero' := funext fun k ↦ by simp
      map_add' := fun M N ↦ funext fun k ↦ by simp [Matrix.add_mulVec]
      commutes' := fun r ↦ funext fun k ↦ by simp [hv_zero k] }
  have hφ_A : φ ⟨A, adjMatrix_mem_integralSpectralAlgebra S⟩ = ![2, 0, -2] := by
    ext k; fin_cases k
    · change (A *ᵥ v 0) 0 = 2; rw [hA_mulVec.1]; simp [hv_zero 0]
    · change (A *ᵥ v 1) 0 = 0; rw [hA_mulVec.2.1]; simp
    · change (A *ᵥ v 2) 0 = -2; rw [hA_mulVec.2.2]; simp [hv_zero 2]
  have hφ_A2 : φ ⟨A ^ 2, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) 2⟩ =
      ![4, 0, 4] := by
    have hsq : (⟨A ^ 2, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) 2⟩ :
        integralSpectralAlgebra S) = ⟨A, adjMatrix_mem_integralSpectralAlgebra S⟩ ^ 2 := by
      ext; simp
    rw [hsq, map_pow, hφ_A]; ext k; fin_cases k <;> norm_num
  have hr : Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) = 3 := by
    rw [finrank_spectralAlgebra_eq_natDegree_minpoly, q2_minpoly]; compute_degree!
  let B := integralSpectralAlgebraBasis S
  have hrepr : ∀ M : integralSpectralAlgebra S, ∃ c₀ c₁ c₂ : ℤ,
      M = c₀ • 1 + c₁ • ⟨A, adjMatrix_mem_integralSpectralAlgebra S⟩ +
        c₂ • ⟨A ^ 2, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) 2⟩ := by
    intro M
    refine ⟨B.repr M ⟨0, by omega⟩, B.repr M ⟨1, by omega⟩, B.repr M ⟨2, by omega⟩, ?_⟩
    have hsum := (B.sum_repr M).symm
    have hfin3 : ∀ f : Fin (Module.finrank ℚ (spectralAlgebra ℚ
        (SimpleGraph.addCayley (S : Set G)))) → integralSpectralAlgebra S,
        ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := fun f ↦ by
      rw [← Equiv.sum_comp (finCongr hr).symm f, Fin.sum_univ_three]; rfl
    conv_lhs => rw [hsum, hfin3]
    congr 1
    · congr 1 <;> [apply Subtype.ext; apply Subtype.ext] <;> simp [B, A]
    · apply Subtype.ext; simp [B, A]
  have hφ_comb : ∀ c₀ c₁ c₂ : ℤ,
      φ (c₀ • 1 + c₁ • ⟨A, adjMatrix_mem_integralSpectralAlgebra S⟩ +
        c₂ • ⟨A ^ 2, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) 2⟩) =
        ![c₀ + 2 * c₁ + 4 * c₂, c₀, c₀ - 2 * c₁ + 4 * c₂] := by
    intro c₀ c₁ c₂; ext k
    simp only [map_add, map_zsmul, map_one, hφ_A, hφ_A2, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul]
    fin_cases k <;> simp <;> ring
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro M hM; obtain ⟨c₀, c₁, c₂, rfl⟩ := hrepr M; rw [hφ_comb] at hM
    have h0 : c₀ + 2 * c₁ + 4 * c₂ = 0 := congrFun hM 0
    have h1 : c₀ = 0 := congrFun hM 1
    have h2 : c₀ - 2 * c₁ + 4 * c₂ = 0 := congrFun hM 2
    have hc₁ : c₁ = 0 := by linarith
    have hc₂ : c₂ = 0 := by linarith
    simp [h1, hc₁, hc₂]
  let θ : (Fin 3 → ℤ) →+ ZMod 2 × ZMod 8 :=
    { toFun := fun f ↦ (((f 0 - f 1 : ℤ) : ZMod 2), ((f 0 + f 2 - 2 * f 1 : ℤ) : ZMod 8))
      map_zero' := by simp
      map_add' := fun f g ↦ by ext <;> simp <;> ring }
  have hθ_surj : Function.Surjective θ := by
    rintro ⟨u, v⟩
    refine ⟨![(u.val : ℤ), 0, (v.val : ℤ) - (u.val : ℤ)], ?_⟩
    ext <;> simp [θ]
  have hker_eq :
      AddMonoidHom.ker θ = AddMonoidHom.range (φ : integralSpectralAlgebra S →+ _) := by
    ext f; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hf
      have hf1 : ((f 0 - f 1 : ℤ) : ZMod 2) = 0 := congrArg Prod.fst hf
      have hf2 : ((f 0 + f 2 - 2 * f 1 : ℤ) : ZMod 8) = 0 := congrArg Prod.snd hf
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hf1 hf2
      obtain ⟨a, ha⟩ := hf1; obtain ⟨b, hb⟩ := hf2; norm_num at ha hb
      refine ⟨(f 1) • 1 + (a - 2 * b) • ⟨A, adjMatrix_mem_integralSpectralAlgebra S⟩ +
        b • ⟨A ^ 2, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) 2⟩, ?_⟩
      change φ _ = f; rw [hφ_comb]; ext k
      fin_cases k
      · change f 1 + 2 * (a - 2 * b) + 4 * b = f 0; linarith
      · rfl
      · change f 1 - 2 * (a - 2 * b) + 4 * b = f 2; linarith
    · rintro ⟨M, rfl⟩; obtain ⟨c₀, c₁, c₂, rfl⟩ := hrepr M
      change θ (φ _) = 0; rw [hφ_comb]; ext
      · change (((c₀ + 2 * c₁ + 4 * c₂) - c₀ : ℤ) : ZMod 2) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c₁ + 2 * c₂, by ring⟩
      · change (((c₀ + 2 * c₁ + 4 * c₂) + (c₀ - 2 * c₁ + 4 * c₂) - 2 * c₀ : ℤ) : ZMod 8) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c₂, by ring⟩
  have hidx : (AddMonoidHom.range (φ : integralSpectralAlgebra S →+ (Fin 3 → ℤ))).index = 16 := by
    rw [← hker_eq, AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective θ hθ_surj).toEquiv,
      Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, ZMod.card]
  exact ⟨φ, hφ_inj, hφ_A, hidx⟩

/-- For any $d \ge 1$, $\zeta_d + \zeta_d^{-1}$ belongs to the maximal real subfield
$\mathbb{Q}(\zeta_d)^+$. -/
lemma add_inv_mem_maximalReal (d : ℕ) [NeZero d] :
    let : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
      @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
    let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
    ζ + ζ⁻¹ ∈ NumberField.maximalRealSubfield (CyclotomicField d ℚ) := by
  intro instCyc ζ
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  have hnorm : ‖φ ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d)).mp
      (by rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one])
  have hstar : star (φ ζ) = (φ ζ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right
      (by rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow])).symm
  rw [map_add, star_add, hstar, map_inv₀, star_inv₀, hstar, inv_inv, add_comm]

/-- Section 22 (real cyclotomic integers): for any $d \ge 1$, the ring of integers
$\mathcal{O}_{\mathbb{Q}(\zeta_d)^+}$ of the maximal real subfield equals
$\mathbb{Z}[\zeta_d + \zeta_d^{-1}]$. -/
theorem ringOfIntegers_maximalRealSubfield_eq_adjoin (d : ℕ) [NeZero d] :
    let : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
      @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
    let Kplus := NumberField.maximalRealSubfield (CyclotomicField d ℚ)
    let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
    let β : Kplus := ⟨ζ + ζ⁻¹, add_inv_mem_maximalReal d⟩
    Algebra.adjoin ℤ ({β} : Set Kplus) = integralClosure ℤ Kplus ∧
      Nonempty (Algebra.adjoin ℤ ({β} : Set Kplus) ≃ₐ[ℤ] NumberField.RingOfIntegers Kplus) := by
  intro instCyc Kplus ζ β
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have : NumberField (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.numberField {d} ℚ (CyclotomicField d ℚ)
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos d)
  have hζ_inv_int : IsIntegral ℤ ζ⁻¹ := by
    have hinv : ζ⁻¹ = ζ ^ (d - 1) := by
      apply mul_right_cancel₀ (hζ.ne_zero (NeZero.ne d))
      rw [inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne d)), ← pow_succ,
        Nat.sub_add_cancel (NeZero.one_le), hζ.pow_eq_one]
    rw [hinv]; exact hζ_int.pow (d - 1)
  have hβ_int : IsIntegral ℤ β := isIntegral_algebraMap_iff.mp (hζ_int.add hζ_inv_int)
  have hadj_eq : Algebra.adjoin ℤ ({β} : Set Kplus) = integralClosure ℤ Kplus := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hβ_int
    · intro x hx
      by_cases hd2 : d ≤ 2
      · have hfin : Module.finrank ℚ Kplus = 1 := by
          rw [finrank_maximalRealSubfield_cyclotomic_nat d (NeZero.pos d)]
          have : d = 1 ∨ d = 2 := by have := NeZero.pos d; omega
          rcases this with rfl | rfl <;> decide
        have hfin_Kd : FiniteDimensional ℚ (CyclotomicField d ℚ) := inferInstance
        have : FiniteDimensional ℚ Kplus :=
          FiniteDimensional.of_injective
            (IsScalarTower.toAlgHom ℚ Kplus (CyclotomicField d ℚ)).toLinearMap
            Subtype.val_injective
        let f : ℚ →ₐ[ℚ] Kplus := Algebra.ofId ℚ Kplus
        have hsurj : Function.Surjective f :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
            (by rw [Module.finrank_self, hfin])).mp (RingHom.injective f.toRingHom)
        obtain ⟨q, rfl⟩ := hsurj x
        obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hx)
        rw [show q = (n : ℚ) by simpa using hn.symm, map_intCast]; exact intCast_mem _ n
      · have hd3 : 3 ≤ d := by omega
        let Rplus := Algebra.adjoin ℤ ({β} : Set Kplus)
        let R0 : Subalgebra ℤ (CyclotomicField d ℚ) :=
          Rplus.map (IsScalarTower.toAlgHom ℤ Kplus (CyclotomicField d ℚ))
        have hβ0_mem : ζ + ζ⁻¹ ∈ R0 := ⟨β, Algebra.subset_adjoin rfl, rfl⟩
        let W : Subalgebra ℤ (CyclotomicField d ℚ) :=
          { carrier := {w : CyclotomicField d ℚ | ∃ u ∈ R0, ∃ v ∈ R0, w = u + v * ζ}
            mul_mem' := by
              rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
              refine ⟨u₁ * u₂ - v₁ * v₂, sub_mem (mul_mem hu₁ hu₂) (mul_mem hv₁ hv₂),
                u₁ * v₂ + v₁ * u₂ + v₁ * v₂ * (ζ + ζ⁻¹),
                add_mem (add_mem (mul_mem hu₁ hv₂) (mul_mem hv₁ hu₂))
                  (mul_mem (mul_mem hv₁ hv₂) hβ0_mem), ?_⟩
              have hinv : ζ * ζ = (ζ + ζ⁻¹) * ζ - 1 := by
                rw [add_mul, inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne d))]; ring
              calc (u₁ + v₁ * ζ) * (u₂ + v₂ * ζ)
                  = u₁ * u₂ + (u₁ * v₂ + v₁ * u₂) * ζ + v₁ * v₂ * (ζ * ζ) := by ring
                _ = u₁ * u₂ + (u₁ * v₂ + v₁ * u₂) * ζ +
                      v₁ * v₂ * ((ζ + ζ⁻¹) * ζ - 1) := by rw [hinv]
                _ = u₁ * u₂ - v₁ * v₂ +
                      (u₁ * v₂ + v₁ * u₂ + v₁ * v₂ * (ζ + ζ⁻¹)) * ζ := by ring
            one_mem' := ⟨1, one_mem R0, 0, zero_mem R0, by simp⟩
            add_mem' := by
              rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
              exact ⟨u₁ + u₂, add_mem hu₁ hu₂, v₁ + v₂, add_mem hv₁ hv₂, by ring⟩
            zero_mem' := ⟨0, zero_mem R0, 0, zero_mem R0, by simp⟩
            algebraMap_mem' := fun n ↦
              ⟨algebraMap ℤ (CyclotomicField d ℚ) n, Subalgebra.algebraMap_mem R0 n,
                0, zero_mem R0, by simp⟩ }
        have hx_int_Kd : IsIntegral ℤ (x : CyclotomicField d ℚ) := IsIntegral.algebraMap hx
        have hx_adj_ζ : (x : CyclotomicField d ℚ) ∈
            Algebra.adjoin ℤ ({ζ} : Set (CyclotomicField d ℚ)) := by
          obtain ⟨y, hy⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton
            hζ).isIntegral_iff.mp hx_int_Kd
          rw [← hy]; exact y.2
        have hx_W : (x : CyclotomicField d ℚ) ∈ W :=
          (Algebra.adjoin_le_iff.mpr fun _ hmem ↦ by
            rcases Set.mem_singleton_iff.mp hmem with rfl
            exact ⟨0, zero_mem R0, 1, one_mem R0, by simp⟩) hx_adj_ζ
        obtain ⟨u, hu, v, hv, hxv⟩ := hx_W
        let σ : CyclotomicField d ℚ ≃ₐ[ℚ] CyclotomicField d ℚ :=
          (IsCyclotomicExtension.autEquivPow (CyclotomicField d ℚ)
            (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d))).symm (-1 : (ZMod d)ˣ)
        have hσ_ζ : σ ζ = ζ⁻¹ := by
          dsimp [σ]
          rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta]
          have hdvd : d ∣ ((-1 : (ZMod d)ˣ) : ZMod d).val + 1 := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
              ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, neg_add_cancel]
          apply mul_right_cancel₀ (hζ.ne_zero (NeZero.ne d))
          rw [← pow_succ, (hζ.pow_eq_one_iff_dvd _).mpr hdvd,
            inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne d))]
        have hσ_β : σ (ζ + ζ⁻¹) = ζ + ζ⁻¹ := by
          rw [map_add, map_inv₀, hσ_ζ, inv_inv, add_comm]
        have hσ_fixes_R0 : ∀ w ∈ R0, σ w = w := by
          rintro w ⟨w', hw', rfl⟩
          change σ (w' : CyclotomicField d ℚ) = (w' : CyclotomicField d ℚ)
          refine Algebra.adjoin_induction (s := ({β} : Set Kplus))
            (p := fun (y : Kplus) _ ↦ σ (y : CyclotomicField d ℚ) = (y : CyclotomicField d ℚ))
            (fun z hz ↦ by rcases Set.mem_singleton_iff.mp hz with rfl; exact hσ_β)
            (fun n ↦ by
              change σ ((algebraMap ℤ Kplus n : Kplus) : CyclotomicField d ℚ) =
                ((algebraMap ℤ Kplus n : Kplus) : CyclotomicField d ℚ)
              rw [eq_intCast, SubringClass.coe_intCast, map_intCast])
            (fun a b _ _ ha hb ↦ by change σ (↑a + ↑b) = ↑a + ↑b; rw [map_add, ha, hb])
            (fun a b _ _ ha hb ↦ by change σ (↑a * ↑b) = ↑a * ↑b; rw [map_mul, ha, hb])
            hw'
        have hσ_fixes_x : σ (x : CyclotomicField d ℚ) = (x : CyclotomicField d ℚ) := by
          let φ_rat : CyclotomicField d ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
          let φ0 : CyclotomicField d ℚ →+* ℂ := φ_rat.toRingHom
          let conj_φ : CyclotomicField d ℚ →ₐ[ℚ] ℂ :=
            (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp φ_rat
          let φ_σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ := φ_rat.comp σ.toAlgHom
          have hagree : conj_φ ζ = φ_σ ζ := by
            have hnorm : ‖φ0 ζ‖ = 1 :=
              (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d)).mp
                (by rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one])
            have hstar : star (φ0 ζ) = (φ0 ζ)⁻¹ := (inv_eq_of_mul_eq_one_right (by
              rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow])).symm
            change star (φ0 ζ) = φ0 (σ ζ); rw [hσ_ζ, map_inv₀, hstar]
          have htop : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField d ℚ)) = ⊤ :=
            IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
          have heq_alg : conj_φ = φ_σ := by
            apply AlgHom.ext; intro y
            have hy : y ∈ Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField d ℚ)) := by
              rw [htop]; trivial
            refine Algebra.adjoin_induction
              (fun z hz ↦ by rcases Set.mem_singleton_iff.mp hz with rfl; exact hagree)
              (fun q ↦ by simp)
              (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
              (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb])
              hy
          have hx_real : star (φ0 (x : CyclotomicField d ℚ)) = φ0 (x : CyclotomicField d ℚ) :=
            (NumberField.mem_maximalRealSubfield_iff _).mp x.2 φ0
          have hcomp := congrArg (fun f : CyclotomicField d ℚ →ₐ[ℚ] ℂ ↦
            f (x : CyclotomicField d ℚ)) heq_alg
          change star (φ0 (x : CyclotomicField d ℚ)) = φ0 (σ (x : CyclotomicField d ℚ)) at hcomp
          rw [hx_real] at hcomp; exact φ0.injective hcomp.symm
        have hdiff : v * (ζ - ζ⁻¹) = 0 := by
          have h1 : (x : CyclotomicField d ℚ) = u + v * ζ⁻¹ := by
            calc (x : CyclotomicField d ℚ) = σ (x : CyclotomicField d ℚ) := hσ_fixes_x.symm
              _ = σ (u + v * ζ) := by rw [hxv]
              _ = σ u + σ v * σ ζ := by rw [map_add, map_mul]
              _ = u + v * ζ⁻¹ := by rw [hσ_fixes_R0 u hu, hσ_fixes_R0 v hv, hσ_ζ]
          calc v * (ζ - ζ⁻¹) = (u + v * ζ) - (u + v * ζ⁻¹) := by ring
            _ = (x : CyclotomicField d ℚ) - (x : CyclotomicField d ℚ) := by rw [← hxv, ← h1]
            _ = 0 := sub_self _
        have hζ_ne_inv : ζ - ζ⁻¹ ≠ 0 := by
          intro h0
          have hsq : ζ ^ 2 = 1 := by
            calc ζ ^ 2 = ζ * ζ⁻¹ := by rw [sq, ← sub_eq_zero.mp h0]
              _ = 1 := mul_inv_cancel₀ (hζ.ne_zero (NeZero.ne d))
          have hle2 := Nat.le_of_dvd (by decide) ((hζ.pow_eq_one_iff_dvd 2).mp hsq)
          omega
        have hv0 : v = 0 := (mul_eq_zero.mp hdiff).resolve_right hζ_ne_inv
        rw [hv0, zero_mul, add_zero] at hxv
        obtain ⟨u', hu', huu'⟩ := hu
        rwa [Subtype.ext (hxv.trans huu'.symm)]
  exact ⟨hadj_eq, ⟨(Subalgebra.equivOfEq _ _ hadj_eq :
    Algebra.adjoin ℤ ({β} : Set Kplus) ≃ₐ[ℤ] NumberField.RingOfIntegers Kplus)⟩⟩

/-- Section 22 (cyclic integral Wedderburn inclusion): for $n \ge 2$, the rational Wedderburn
decomposition `spectralAlgebra_cyclic_equiv_prod` restricts to an injective $\mathbb{Z}$-algebra
homomorphism
$$\mathcal{A}_{\mathbb{Z}}(C_n) \;\hookrightarrow\;
  \prod_{d \mid n} \mathcal{O}_{\mathbb{Q}(\zeta_d)^+}.$$ -/
theorem integralSpectralAlgebra_cyclic_inclusion (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ φ : integralSpectralAlgebra (cyclicConnectionSet n) →ₐ[ℤ]
        ∀ d : n.divisors,
          NumberField.RingOfIntegers (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)),
      Function.Injective φ ∧
      ∀ (M : integralSpectralAlgebra (cyclicConnectionSet n)) (d : n.divisors),
        (φ M d : NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) =
          spectralAlgebra_cyclic_equiv_prod n hn (integralToRationalAlgHom _ M) d := by
  let S := cyclicConnectionSet n
  let ι := integralToRationalAlgHom S
  let Ψ : integralSpectralAlgebra S →ₐ[ℤ]
      ∀ d : n.divisors, NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ) :=
    ((spectralAlgebra_cyclic_equiv_prod n hn).toAlgHom.restrictScalars ℤ).comp ι
  have hΨ_mem : ∀ (M : integralSpectralAlgebra S) (d : n.divisors), IsIntegral ℤ (Ψ M d) := by
    intro M d
    have hA_int : IsIntegral ℤ
        (Ψ ⟨(SimpleGraph.addCayley (S : Set (ZMod n))).adjMatrix ℤ,
          adjMatrix_mem_integralSpectralAlgebra S⟩ d) := by
      have : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
      have : IsCyclotomicExtension {d.1} ℚ (CyclotomicField d.1 ℚ) :=
        @CyclotomicField.isCyclotomicExtension d.1 inferInstance ℚ _ _
      let ζd := IsCyclotomicExtension.zeta d.1 ℚ (CyclotomicField d.1 ℚ)
      have hζd : IsPrimitiveRoot ζd d.1 := IsCyclotomicExtension.zeta_spec d.1 ℚ _
      have hζd_int : IsIntegral ℤ ζd := hζd.isIntegral (NeZero.pos d.1)
      have hζd_inv_int : IsIntegral ℤ ζd⁻¹ := by
        have hinv : ζd⁻¹ = ζd ^ (d.1 - 1) := by
          apply mul_right_cancel₀ (hζd.ne_zero (NeZero.ne d.1))
          rw [inv_mul_cancel₀ (hζd.ne_zero (NeZero.ne d.1)), ← pow_succ,
            Nat.sub_add_cancel (NeZero.one_le), hζd.pow_eq_one]
        rw [hinv]; exact hζd_int.pow (d.1 - 1)
      have hιA : ι ⟨(SimpleGraph.addCayley (S : Set (ZMod n))).adjMatrix ℤ,
          adjMatrix_mem_integralSpectralAlgebra S⟩ =
          ⟨(SimpleGraph.addCayley (S : Set (ZMod n))).adjMatrix ℚ,
            Algebra.subset_adjoin rfl⟩ := by
        apply Subtype.ext; ext u v; simp [ι, SimpleGraph.adjMatrix_apply]
      have hval : ((Ψ ⟨(SimpleGraph.addCayley (S : Set (ZMod n))).adjMatrix ℤ,
          adjMatrix_mem_integralSpectralAlgebra S⟩ d :
          NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) :
          CyclotomicField d.1 ℚ) = if n = 2 then ζd else ζd + ζd⁻¹ := by
        dsimp [Ψ]; rw [hιA]; exact spectralAlgebra_cyclic_equiv_prod_apply_adjMatrix n hn d
      rw [← isIntegral_algebraMap_iff
        (A := NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))
        (B := CyclotomicField d.1 ℚ)]
      change IsIntegral ℤ ((Ψ _ d : NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) :
        CyclotomicField d.1 ℚ)
      rw [hval]
      split_ifs <;> [exact hζd_int; exact hζd_int.add hζd_inv_int]
    refine Algebra.adjoin_induction (p := fun X _ ↦ ∀ hX, IsIntegral ℤ (Ψ ⟨X, hX⟩ d))
      (fun _ hX _ ↦ by rcases Set.mem_singleton_iff.mp hX with rfl; exact hA_int)
      (fun r hX ↦ by
        have hsub : (⟨algebraMap ℤ (Matrix (ZMod n) (ZMod n) ℤ) r, hX⟩ :
            integralSpectralAlgebra S) = algebraMap ℤ (integralSpectralAlgebra S) r := rfl
        rw [hsub, AlgHom.commutes]; exact isIntegral_algebraMap)
      (fun x y hx hy hx_ind hy_ind hxy ↦ by
        have hsub : (⟨x + y, hxy⟩ : integralSpectralAlgebra S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hsub, map_add, Pi.add_apply]; exact (hx_ind hx).add (hy_ind hy))
      (fun x y hx hy hx_ind hy_ind hxy ↦ by
        have hsub : (⟨x * y, hxy⟩ : integralSpectralAlgebra S) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [hsub, map_mul, Pi.mul_apply]; exact (hx_ind hx).mul (hy_ind hy))
      M.2 M.2
  let φ : integralSpectralAlgebra S →ₐ[ℤ]
      ∀ d : n.divisors,
        NumberField.RingOfIntegers (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) :=
    { toFun := fun M d ↦ ⟨Ψ M d, hΨ_mem M d⟩
      map_one' := funext fun d ↦ Subtype.ext (congrFun (map_one Ψ) d)
      map_mul' := fun M N ↦ funext fun d ↦ Subtype.ext (congrFun (map_mul Ψ M N) d)
      map_zero' := funext fun d ↦ Subtype.ext (congrFun (map_zero Ψ) d)
      map_add' := fun M N ↦ funext fun d ↦ Subtype.ext (congrFun (map_add Ψ M N) d)
      commutes' := fun r ↦ funext fun d ↦ Subtype.ext (congrFun (AlgHom.commutes Ψ r) d) }
  have hφ_inj : Function.Injective φ := fun M N hMN ↦
    integralToRationalAlgHom_injective S ((spectralAlgebra_cyclic_equiv_prod n hn).injective
      (funext fun d ↦ congrArg Subtype.val (congrFun hMN d)))
  exact ⟨φ, hφ_inj, fun M d ↦ rfl⟩

end IntegralOrders

end Papers.arxiv_2609_09222
