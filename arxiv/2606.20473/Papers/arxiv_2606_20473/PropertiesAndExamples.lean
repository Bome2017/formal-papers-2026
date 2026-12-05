module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.BraidFlipFunctor
public import Papers.arxiv_2606_20473.OrthogGaugeEquiv

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Properties of $f_{n+3}$ and $f'_{n+3}$, Pure Braids, Borromean Incompleteness, and Errata

This module completes the formalization of `main-en.tex`
(`arXiv:2606.20473`), covering Section 2.4 (`L484--496`), Section 3 (`L497--504`), Appendix B
(`L600--959`), the repaired 5-factor Korepanov pentagon equation (`L379--404`), and public
counterexample witnesses for all repairable typographical/notational discrepancies in the preprint:

1. **Section 2.4 (`main-en.tex` L484--487)**:
   - Complex orthogonality $M^{\mathsf{T}} M = M M^{\mathsf{T}} = I_{2n+1}$ for every morphism
     image under `orthogRepFunctor` (`orthogRepFunctor_map_orthogonal`) and `colBraidOrthogRep`
     (`colBraidOrthogRep_map_orthogonal`).
   - Non-orthogonality of `rationalRepFunctor` (`rationalRepFunctor_not_orthogonal`) and
     `colBraidRationalRep` (`colBraidRationalRep_not_orthogonal`).
2. **Section 3 (`main-en.tex` L501)**:
   - Covariant pure-braid group homomorphisms `pureBraidRationalFieldHom`, `pureBraidRationalHom`,
     and `pureBraidOrthogHom` from `TauCeti.BraidGroup.pureSubgroup n` to $\mathrm{GL}_{2n+1}$.
   - Universal pure-braid unipotency, unit diagonal ($M_{kk} = 1$), unit determinant
     ($\det M = 1$), and pairwise commutativity (`pureBraid_rational_unipotent`,
     `pureBraid_orthog_unipotent`), together with universal non-triviality on $\sigma_0^2 \in PB_2$
     (`pureBraidRationalFieldHom_sigma_sq_ne_one`, `pureBraidOrthogHom_sigma_sq_ne_one`).
3. **Section 2.4 Borromean Braid (`main-en.tex` L488--496, Figure 11)**:
   - `borromeanBraid := (\sigma_0 \sigma_1^{-1})^3 \in PB_3`, `borromeanBraid_ne_one`,
     `borromeanBraid_eq_commutator`, and triviality of both matrix invariants
     (`pureBraidRationalFieldHom_borromean_eq_one`, `pureBraidOrthogHom_borromean_eq_one`).
4. **Appendix B Pure Braids (`main-en.tex` L600--959)**:
   - Explicit pure braids $b_{\zeta_4 \zeta_7}$ and $b_{\zeta_5 \zeta_6}$ in `BraidGroup 4`,
     their commutation relation $b_{ij} b_{kl} = b_{kl} b_{ij}$ (`appBPureBraids_commute`), and
     the orthogonality, unit-diagonal, unit-determinant, and commutation properties of their
     $9 \times 9$ representation matrices (`appBPureBraids_orthog_props`).
5. **Repaired Equations and Errata Counterexamples (`README.md#formalization-notes`)**:
   - `korepanov_pentagon_3x3_repaired` and `erratum_eq_pentagon_korep_typo_2345`
     (`main-en.tex:400,402`),
   - `erratum_word_product_order_noncomm` (`main-en.tex:362,465`),
   - `erratum_complex_params_cross_ratio_not_real` (`main-en.tex:411`),
   - `erratum_appB_printed_row_not_unit_norm` (`main-en.tex:933`).
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry Matrix

/-! ### 1. Coloring-Object Relabeling and Section 2.4 Orthogonality vs Non-Orthogonality -/

/-- Composition law for `mapStrictTriangulation` under permutation multiplication. -/
theorem mapStrictTriangulation_mul {V : Type*} [Fintype V] [DecidableEq V]
    (φ ψ : Equiv.Perm V) (T : StrictTriangulation V) :
    mapStrictTriangulation (φ * ψ) T =
      mapStrictTriangulation φ (mapStrictTriangulation ψ T) := by
  apply extStrictTriangulation
  · simp [Function.comp_def]
  · ext t
    simp only [mapStrictTriangulation_tris, Finset.mem_map, Equiv.toEmbedding_apply,
      mapOrientedTriangleEquiv_apply]
    have hmul : ∀ t₀ : OrientedTriangle V,
        mapOrientedTriangle (φ * ψ) t₀ =
          mapOrientedTriangle φ (mapOrientedTriangle ψ t₀) := fun t₀ ↦ by
      ext u v; simp [Equiv.Perm.mul_def]
    simp only [hmul]
    exact ⟨fun ⟨t₀, ht₀, heq⟩ ↦ ⟨_, ⟨t₀, ht₀, rfl⟩, heq⟩,
      fun ⟨_, ⟨t₀, ht₀, rfl⟩, heq⟩ ↦ ⟨t₀, ht₀, heq⟩⟩

/-- Every object in the image of `colBraidToFlipGroupoid` is a permutation relabeling of the
standard caterpillar triangulation `stdBaseStrictTriangulation n`. -/
theorem colBraidToFlipGroupoid_obj_tri_eq (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (c : ColoredBraidGroupoid n) :
    let φ : Equiv.Perm (Fin (n + 3)) :=
      (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).1 * coloringPerm n c.coloring
    ((colBraidToFlipGroupoid n outer h_outer).obj c).val.tri =
      mapStrictTriangulation φ (stdBaseStrictTriangulation n) := by
  dsimp only [colBraidToFlipGroupoid_def, Functor.comp_obj, colBraidToFlipGroupoidStd_obj,
    AbstractFlipGroupoid.mapPermFunctor_obj, baseFlipTriangulation_def,
    mapPermFlipTriangulation_tri, stdBaseFlipTriangulation_tri]
  exact (mapStrictTriangulation_mul _ _ _).symm

/-- Every `FlipWord` maps under `orthogWordMatrixProduct` to a complex-orthogonal matrix. -/
theorem orthogWordMatrixProduct_orthogonal {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    (orthogWordMatrixProduct ζ w)ᵀ * orthogWordMatrixProduct ζ w = 1 ∧
      orthogWordMatrixProduct ζ w * (orthogWordMatrixProduct ζ w)ᵀ = 1 := by
  induction w with
  | nil _ =>
    change (1 : Matrix _ _ ℂ)ᵀ * 1 = 1 ∧ (1 : Matrix _ _ ℂ) * (1 : Matrix _ _ ℂ)ᵀ = 1
    simp
  | @cons Ha Hb Hc h rest ih =>
    change (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h)ᵀ *
        (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h) = 1 ∧
      (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h) *
        (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h)ᵀ = 1
    refine ⟨?_, ?_⟩
    · calc (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h)ᵀ *
            (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h)
        _ = (orthogFlipMatrix ζ h)ᵀ *
            ((orthogWordMatrixProduct ζ rest)ᵀ * orthogWordMatrixProduct ζ rest) *
            orthogFlipMatrix ζ h := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [ih.1, Matrix.mul_one, orthogFlipMatrix_transpose_mul_self ζ hζ h]
    · calc (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h) *
            (orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h)ᵀ
        _ = orthogWordMatrixProduct ζ rest *
            (orthogFlipMatrix ζ h * (orthogFlipMatrix ζ h)ᵀ) *
            (orthogWordMatrixProduct ζ rest)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [orthogFlipMatrix_mul_transpose_self ζ hζ h, Matrix.mul_one, ih.2]

/-- **Section 2.4 (`main-en.tex` L486)**: every matrix in the image of $f'_{n+3}$
(`orthogRepFunctor`) is complex orthogonal ($M^{\mathsf{T}} M = I_{2n+1}$ and
$M M^{\mathsf{T}} = I_{2n+1}$). -/
theorem orthogRepFunctor_map_orthogonal {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {X Y : AbstractFlipGroupoid n outer} (g : X ⟶ Y) :
    let M := ((orthogRepFunctor ζ hζ).map g).val
    Mᵀ * M = 1 ∧ M * Mᵀ = 1 := by
  rcases X with ⟨H₁⟩; rcases Y with ⟨H₂⟩
  obtain ⟨w, rfl⟩ : ∃ w : FlipWord H₁ H₂, g = AbstractFlipGroupoid.ofWord w :=
    Quotient.inductionOn g fun w ↦ ⟨w, rfl⟩
  dsimp only
  rw [orthogRepFunctor_ofWord_val]
  exact orthogWordMatrixProduct_orthogonal ζ hζ w

/-- **Section 2.4 (`main-en.tex` L486)**: every colored braid in $\mathrm{ColB}(n)$ maps under
`colBraidOrthogRep` to a complex-orthogonal matrix. -/
theorem colBraidOrthogRep_map_orthogonal {n : ℕ} (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {c₁ c₂ : ColoredBraidGroupoid n} (f : c₁ ⟶ c₂) :
    let M := ((colBraidOrthogRep n outer h_outer ζ hζ).map f).val
    Mᵀ * M = 1 ∧ M * Mᵀ = 1 :=
  orthogRepFunctor_map_orthogonal ζ hζ ((colBraidToFlipGroupoid n outer h_outer).map f)

private lemma rationalFieldRepFunctor_map_flipGen_val {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    ((rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.flipGen h)).val =
      rationalFlipMatrix ζ h := by
  change ((rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.ofWord (.cons h (.nil H₂)))).val
    = _
  rw [rationalFieldRepFunctor_ofWord_val]
  exact Matrix.one_mul _

/-- **Section 2.4 (`main-en.tex` L486)**: the matrices in the image of the rational representation
$f_{n+3}$ (`rationalRepFunctor`) are in general not orthogonal
($M^{\mathsf{T}} M \neq I_{2n+1}$). -/
theorem rationalRepFunctor_not_orthogonal :
    ∃ (H₁ H₂ : FlipTriangulation 2 (stdOuter 2))
      (g : (⟨H₁⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) ⟶ ⟨H₂⟩),
      let M := ((rationalRepFunctor (stdRatParams 2) (stdRatParams_injective 2)).map g).val
      Mᵀ * M ≠ 1 := by
  let H₁ : FlipTriangulation 2 (stdOuter 2) :=
    ⟨fin5Triangulation, by rw [fin5Triangulation_outer]; ext i; fin_cases i <;> rfl⟩
  let H₂ : FlipTriangulation 2 (stdOuter 2) :=
    ⟨fin5FlippedTriangulation, by rw [fin5FlippedTriangulation_outer]; ext i; fin_cases i <;> rfl⟩
  have hflip : IsSingleFlip H₁ H₂ := ⟨1, 2, 3, 4, fin5_isFlipPair⟩
  refine ⟨H₁, H₂, AbstractFlipGroupoid.flipGen hflip, ?_⟩
  dsimp only
  rw [rationalFieldRepFunctor_map_flipGen_val]
  intro horth
  rcases (isFlipPair_iff _ _ _ _ _ _).mp fin5_isFlipPair with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, ht1, -, ht1', -, -⟩
  let t1 := OrientedTriangle.mk (1 : Fin 5) 2 3 huv hvw hwu
  let t1' := OrientedTriangle.mk (1 : Fin 5) 2 4 huv hvz hzu
  let c := (triBasisEquiv H₁).symm ⟨t1, ht1⟩
  let r₁ := (triBasisEquiv H₂).symm ⟨t1', ht1'⟩
  have hc_tri : (triBasisEquiv H₁ c).1 = t1 :=
    congrArg Subtype.val ((triBasisEquiv H₁).apply_symm_apply ⟨t1, ht1⟩)
  have hr_tri : (triBasisEquiv H₂ r₁).1 = t1' :=
    congrArg Subtype.val ((triBasisEquiv H₂).apply_symm_apply ⟨t1', ht1'⟩)
  let M := rationalFlipMatrix (stdRatParams 2) hflip
  have hM_entry : M r₁ c = 3 / 2 := by
    dsimp only [M, rationalFlipMatrix_def, matOfAmbientOp_def]
    rw [hc_tri, hr_tri, rationalSingleFlipOp_eq_quad (stdRatParams 2) (stdRatParams_injective 2)
      hflip fin5_isFlipPair huv hvw hwu hwz hzu hvz]
    dsimp only [rationalQuadOp_apply, t1, t1', triBasisInd_def]
    have hne : OrientedTriangle.mk (1 : Fin 5) 3 4 hwu.symm hwz hzu ≠
        OrientedTriangle.mk 1 2 3 huv hvw hwu := by
      rw [ne_eq, orientedTriangle_mk_eq_mk_iff]; decide
    simp only [↓reduceIte, hne]
    norm_num [stdRatParams_def]
  have hcc : (Mᵀ * M) c c = 1 := by rw [horth, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hcc
  have hle : M r₁ c * M r₁ c ≤ ∑ k : Fin 5, (Mᵀ c k) * M k c := by
    have hsum_eq : ∑ k : Fin 5, (Mᵀ c k) * M k c = ∑ k : Fin 5, M k c * M k c := rfl
    rw [hsum_eq]
    exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (M k c)) (Finset.mem_univ r₁)
  rw [hcc, hM_entry] at hle
  norm_num at hle

/-! ### 2. Section 3: Pure Braid Homomorphisms, Unipotency, and Non-Triviality -/

/-- Endomorphism `c ⟶ c` in `ColoredBraidGroupoid n` associated to a pure braid
`b ∈ TauCeti.BraidGroup.pureSubgroup n`. -/
@[expose] def pureBraidEnd {n : ℕ} (c : ColoredBraidGroupoid n) (b : TauCeti.BraidGroup n)
    (hb : b ∈ TauCeti.BraidGroup.pureSubgroup n) : c ⟶ c :=
  ⟨b, by simp [TauCeti.BraidGroup.mem_pureSubgroup.mp hb]⟩

@[simp] theorem pureBraidEnd_braid {n : ℕ} (c : ColoredBraidGroupoid n)
    (b : TauCeti.BraidGroup n) (hb : b ∈ TauCeti.BraidGroup.pureSubgroup n) :
    (pureBraidEnd c b hb).braid = b := rfl

@[simp] theorem pureBraidEnd_one {n : ℕ} (c : ColoredBraidGroupoid n) :
    pureBraidEnd c 1 (Subgroup.one_mem _) = 𝟙 c := rfl

theorem pureBraidEnd_mul {n : ℕ} (c : ColoredBraidGroupoid n)
    (b₁ b₂ : TauCeti.BraidGroup n)
    (hb₁ : b₁ ∈ TauCeti.BraidGroup.pureSubgroup n)
    (hb₂ : b₂ ∈ TauCeti.BraidGroup.pureSubgroup n) :
    pureBraidEnd c (b₁ * b₂) (Subgroup.mul_mem _ hb₁ hb₂) =
      pureBraidEnd c b₂ hb₂ ≫ pureBraidEnd c b₁ hb₁ := rfl

/-- Covariant group homomorphism `PB_n →* GL_{2n+1}(K)` obtained by restricting
`colBraidRationalFieldRep` to the vertex automorphism group at coloring `c`. -/
noncomputable def pureBraidRationalFieldHom (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ) (c : ColoredBraidGroupoid n) :
    TauCeti.BraidGroup.pureSubgroup n →* Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K where
  toFun b := (colBraidRationalFieldRep n outer h_outer ζ hζ).map (pureBraidEnd c b.1 b.2)
  map_one' := (colBraidRationalFieldRep n outer h_outer ζ hζ).map_id c
  map_mul' b₁ b₂ := by
    change (colBraidRationalFieldRep n outer h_outer ζ hζ).map
      (pureBraidEnd c b₂.1 b₂.2 ≫ pureBraidEnd c b₁.1 b₁.2) = _
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- Covariant rational pure-braid representation `PB_n →* GL_{2n+1}(ℚ)`. -/
noncomputable abbrev pureBraidRationalHom (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (ζ : Fin (n + 3) → ℚ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid n) :
    TauCeti.BraidGroup.pureSubgroup n →* Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℚ :=
  pureBraidRationalFieldHom n outer h_outer ζ hζ c

/-- Covariant complex-orthogonal pure-braid representation `PB_n →* GL_{2n+1}(ℂ)`. -/
noncomputable def pureBraidOrthogHom (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid n) :
    TauCeti.BraidGroup.pureSubgroup n →* Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ where
  toFun b := (colBraidOrthogRep n outer h_outer ζ hζ).map (pureBraidEnd c b.1 b.2)
  map_one' := (colBraidOrthogRep n outer h_outer ζ hζ).map_id c
  map_mul' b₁ b₂ := by
    change (colBraidOrthogRep n outer h_outer ζ hζ).map
      (pureBraidEnd c b₂.1 b₂.2 ≫ pureBraidEnd c b₁.1 b₁.2) = _
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- **Section 3 (`main-en.tex` L501)**: for every coloring `c`, injective outer boundary `outer`,
field `K`, and injective parameters `ζ : Fin (n + 3) → K`, the matrices of any two pure braids
`b₁, b₂ ∈ PB_n` satisfy `(M₁ - 1) * (M₂ - 1) = 0`, `(M₁ - 1)^2 = 0`, `M₁.det = 1`,
`M₁ * M₂ = M₂ * M₁`, and (when `(2 : K) ≠ 0`, e.g. `K = ℚ`) `M₁ k k = 1` on the main diagonal. -/
theorem pureBraid_rational_unipotent {n : ℕ} (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ) (c : ColoredBraidGroupoid n)
    (b₁ b₂ : TauCeti.BraidGroup.pureSubgroup n) :
    let M₁ := (pureBraidRationalFieldHom n outer h_outer ζ hζ c b₁).val
    let M₂ := (pureBraidRationalFieldHom n outer h_outer ζ hζ c b₂).val
    (M₁ - 1) * (M₂ - 1) = 0 ∧
    (M₁ - 1) * (M₁ - 1) = 0 ∧
    M₁.det = 1 ∧
    M₁ * M₂ = M₂ * M₁ ∧
    ((2 : K) ≠ 0 → ∀ k : Fin (2 * n + 1), M₁ k k = 1) :=
  closedHom_rational_unipotent ζ hζ
    ((AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).1 * coloringPerm n c.coloring)
    (colBraidToFlipGroupoid_obj_tri_eq n outer h_outer c)
    ((colBraidToFlipGroupoid n outer h_outer).map (pureBraidEnd c b₁.1 b₁.2))
    ((colBraidToFlipGroupoid n outer h_outer).map (pureBraidEnd c b₂.1 b₂.2))

/-- **Section 3 (`main-en.tex` L501)**: for every coloring `c`, injective outer boundary `outer`,
and injective real parameters `ζ : Fin (n + 3) → ℝ`, the complex-orthogonal matrices of any two
pure braids `b₁, b₂ ∈ PB_n` satisfy `(M₁ - 1) * (M₂ - 1) = 0`, `M₁.det = 1`, `M₁ * M₂ = M₂ * M₁`,
`M₁ k k = 1` for every diagonal index `k`, and `M₁ᵀ * M₁ = 1`. -/
theorem pureBraid_orthog_unipotent {n : ℕ} (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid n) (b₁ b₂ : TauCeti.BraidGroup.pureSubgroup n) :
    let M₁ := (pureBraidOrthogHom n outer h_outer ζ hζ c b₁).val
    let M₂ := (pureBraidOrthogHom n outer h_outer ζ hζ c b₂).val
    (M₁ - 1) * (M₂ - 1) = 0 ∧
    (M₁ - 1) * (M₁ - 1) = 0 ∧
    M₁.det = 1 ∧
    M₁ * M₂ = M₂ * M₁ ∧
    (∀ k : Fin (2 * n + 1), M₁ k k = 1) ∧
    M₁ᵀ * M₁ = 1 := by
  obtain ⟨h12, h11, hdet, hcomm, hdiag⟩ :=
    closedHom_orthog_unipotent ζ hζ
      ((AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).1 * coloringPerm n c.coloring)
      (colBraidToFlipGroupoid_obj_tri_eq n outer h_outer c)
      ((colBraidToFlipGroupoid n outer h_outer).map (pureBraidEnd c b₁.1 b₁.2))
      ((colBraidToFlipGroupoid n outer h_outer).map (pureBraidEnd c b₂.1 b₂.2))
  have horth := (colBraidOrthogRep_map_orthogonal outer h_outer ζ hζ
    (pureBraidEnd c b₁.1 b₁.2)).1
  exact ⟨h12, h11, hdet, hcomm, hdiag, horth⟩

/-- Ambient `K`-linear operator obtained by composing `rationalQuadOp` along a list of `Quad m`s. -/
private noncomputable def evalRatQuadOpList {m : ℕ} {K : Type*} [Field K] (ζ : Fin m → K) :
    List (Quad m) → (OrientedTriangle (Fin m) → K) →ₗ[K] (OrientedTriangle (Fin m) → K)
  | [] => LinearMap.id
  | q :: qs =>
      if h : q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.1 ∧
          q.2.2.1 ≠ q.2.2.2 ∧ q.2.2.2 ≠ q.1 ∧ q.2.1 ≠ q.2.2.2 then
        (evalRatQuadOpList ζ qs).comp
          (rationalQuadOp ζ q.1 q.2.1 q.2.2.1 q.2.2.2 h.1 h.2.1 h.2.2.1
            h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
      else LinearMap.id

private lemma evalRatQuadOpList_trace {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} {qs : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs H₂) :
    (∀ f : OrientedTriangle (Fin (n + 3)) → K,
      (∀ t ∉ H₁.tri.tris, f t = 0) → ∀ t ∉ H₂.tri.tris, evalRatQuadOpList ζ qs f t = 0) ∧
    ((rationalFieldRepFunctor ζ hζ).map tr.toHom).val =
      matOfAmbientOp H₁ H₂ (evalRatQuadOpList ζ qs) := by
  induction tr with
  | nil H =>
    refine ⟨fun f hf t ht ↦ hf t ht, ?_⟩
    rw [GlobalQuadTrace.toHom_nil, CategoryTheory.Functor.map_id]
    dsimp only [evalRatQuadOpList]
    exact (matOfAmbientOp_id_of_eq_on H (LinearMap.id (R := K)) fun _ _ _ _ ↦ rfl).symm
  | @cons Ha Hb q rqs hq rest ih =>
    let hs := isSingleFlip_stepGlobalFlip Ha q hq
    let hp := isFlipPair_stepGlobalFlip Ha q hq
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
      ⟨h1, h2, h3, h4, h5, h6, -⟩
    have hcond : q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.1 ∧
        q.2.2.1 ≠ q.2.2.2 ∧ q.2.2.2 ≠ q.1 ∧ q.2.1 ≠ q.2.2.2 := ⟨h1, h2, h3, h4, h5, h6⟩
    have heq_op : evalRatQuadOpList ζ (q :: rqs) =
        (evalRatQuadOpList ζ rqs).comp (rationalSingleFlipOp ζ hs) := by
      dsimp only [evalRatQuadOpList]
      rw [dite_eq_left hcond, rationalSingleFlipOp_eq_quad ζ hζ hs hp h1 h2 h3 h4 h5 h6]
    refine ⟨fun f hf t ht ↦ ?_, ?_⟩
    · rw [heq_op, LinearMap.comp_apply]
      exact ih.1 _ (rationalSingleFlipOp_supp ζ hζ hs f hf) t ht
    · rw [GlobalQuadTrace.toHom_cons, CategoryTheory.Functor.map_comp]
      change ((rationalFieldRepFunctor ζ hζ).map rest.toHom).val *
          ((rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.flipGen hs)).val = _
      rw [ih.2, rationalFieldRepFunctor_map_flipGen_val, rationalFlipMatrix_def, heq_op,
        matOfAmbientOp_comp Ha _ Hb _ _ (rationalSingleFlipOp_supp ζ hζ hs)]

private lemma rationalQuadOp_pullback {m : ℕ} {K : Type*} [Field K]
    (φ : Equiv.Perm (Fin m)) (ζ : Fin m → K) (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (f : OrientedTriangle (Fin m) → K) (t : OrientedTriangle (Fin m)) :
    rationalQuadOp ζ (φ u) (φ v) (φ w) (φ z)
        (φ.injective.ne huv) (φ.injective.ne hvw) (φ.injective.ne hwu)
        (φ.injective.ne hwz) (φ.injective.ne hzu) (φ.injective.ne hvz)
        (fun s ↦ f ((mapOrientedTriangleEquiv φ).symm s)) (mapOrientedTriangle φ t) =
      rationalQuadOp (ζ ∘ φ) u v w z huv hvw hwu hwz hzu hvz f t := by
  have hm_iff : ∀ (a b c : Fin m) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a)
      (h1' : φ a ≠ φ b) (h2' : φ b ≠ φ c) (h3' : φ c ≠ φ a),
      mapOrientedTriangle φ t = OrientedTriangle.mk (φ a) (φ b) (φ c) h1' h2' h3' ↔
      t = OrientedTriangle.mk a b c h1 h2 h3 :=
    fun a b c h1 h2 h3 h1' h2' h3' ↦ by
      have hmk : OrientedTriangle.mk (φ a) (φ b) (φ c) h1' h2' h3' =
          mapOrientedTriangle φ (OrientedTriangle.mk a b c h1 h2 h3) :=
        (mapOrientedTriangle_mk φ a b c h1 h2 h3).symm
      rw [hmk]
      exact (mapOrientedTriangleEquiv φ).injective.eq_iff
  have hsymm : ∀ (a b c : Fin m) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a)
      (h1' : φ a ≠ φ b) (h2' : φ b ≠ φ c) (h3' : φ c ≠ φ a),
      (mapOrientedTriangleEquiv φ).symm (OrientedTriangle.mk (φ a) (φ b) (φ c) h1' h2' h3') =
      OrientedTriangle.mk a b c h1 h2 h3 :=
    fun a b c h1 h2 h3 h1' h2' h3' ↦ by
      have hmk : OrientedTriangle.mk (φ a) (φ b) (φ c) h1' h2' h3' =
          (mapOrientedTriangleEquiv φ) (OrientedTriangle.mk a b c h1 h2 h3) :=
        (mapOrientedTriangle_mk φ a b c h1 h2 h3).symm
      rw [hmk, (mapOrientedTriangleEquiv φ).symm_apply_apply]
  have e1 := hm_iff u v z huv hvz hzu (φ.injective.ne huv) (φ.injective.ne hvz)
    (φ.injective.ne hzu)
  have e2 := hm_iff v w z hvw hwz hvz.symm (φ.injective.ne hvw) (φ.injective.ne hwz)
    (φ.injective.ne hvz).symm
  have e3 := hm_iff u v w huv hvw hwu (φ.injective.ne huv) (φ.injective.ne hvw)
    (φ.injective.ne hwu)
  have e4 := hm_iff u w z hwu.symm hwz hzu (φ.injective.ne hwu).symm (φ.injective.ne hwz)
    (φ.injective.ne hzu)
  have s1 := hsymm u v w huv hvw hwu (φ.injective.ne huv) (φ.injective.ne hvw)
    (φ.injective.ne hwu)
  have s2 := hsymm u w z hwu.symm hwz hzu (φ.injective.ne hwu).symm (φ.injective.ne hwz)
    (φ.injective.ne hzu)
  have s0 : (mapOrientedTriangleEquiv φ).symm (mapOrientedTriangle φ t) = t :=
    (mapOrientedTriangleEquiv φ).symm_apply_apply t
  dsimp only [rationalQuadOp_apply, Function.comp_apply]
  simp only [e1, e2, e3, e4, s1, s2, s0]

private lemma mapPermFunctor_rationalFieldRep_eq_one_iff {n : ℕ}
    {outer₁ outer₂ : Fin 3 → Fin (n + 3)} (φ : Equiv.Perm (Fin (n + 3)))
    (hφ : φ ∘ outer₁ = outer₂) {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H : FlipTriangulation n outer₁} (g : (⟨H⟩ : AbstractFlipGroupoid n outer₁) ⟶ ⟨H⟩) :
    ((AbstractFlipGroupoid.mapPermFunctor φ hφ ⋙ rationalFieldRepFunctor ζ hζ).map g).val = 1 ↔
      ((rationalFieldRepFunctor (ζ ∘ φ) (hζ.comp φ.injective)).map g).val = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w : FlipWord H H, g = AbstractFlipGroupoid.ofWord w :=
    Quotient.inductionOn g fun w ↦ ⟨w, rfl⟩
  let objMap : FlipTriangulation n outer₁ → FlipTriangulation n outer₂ := fun X ↦
    ⟨mapStrictTriangulation φ X.tri, by rw [mapStrictTriangulation_outer, X.outer_eq, hφ]⟩
  have hpull_word : ∀ {Ha Hb : FlipTriangulation n outer₁} (u : FlipWord Ha Hb),
      ∃ u_φ : FlipWord (objMap Ha) (objMap Hb),
        (AbstractFlipGroupoid.mapPermFunctor φ hφ).map (AbstractFlipGroupoid.ofWord u) =
          AbstractFlipGroupoid.ofWord u_φ ∧
        ∀ (f : OrientedTriangle (Fin (n + 3)) → K) (t : OrientedTriangle (Fin (n + 3))),
          evalRatAmbientWord ζ u_φ (fun s ↦ f ((mapOrientedTriangleEquiv φ).symm s))
              (mapOrientedTriangle φ t) =
            evalRatAmbientWord (ζ ∘ φ) u f t := by
    intro Ha Hb u
    induction u with
    | nil X =>
      refine ⟨.nil (objMap X),
        by rw [AbstractFlipGroupoid.ofWord_nil, CategoryTheory.Functor.map_id]; rfl,
        fun f t ↦ ?_⟩
      rw [evalRatAmbientWord_nil, LinearMap.id_apply]
      change f ((mapOrientedTriangleEquiv φ).symm (mapOrientedTriangleEquiv φ t)) = f t
      rw [(mapOrientedTriangleEquiv φ).symm_apply_apply]
    | @cons X Y Z h rest ih =>
      obtain ⟨r_φ, hr_hom, hr_op⟩ := ih
      have h_copy := h
      rcases h_copy with ⟨a, b, c, d, hp⟩
      let h_φ : IsSingleFlip (objMap X) (objMap Y) :=
        ⟨φ a, φ b, φ c, φ d, mapStrictTriangulation_isFlipPair φ hp⟩
      refine ⟨.cons h_φ r_φ, ?_, fun f t ↦ ?_⟩
      · rw [AbstractFlipGroupoid.ofWord_cons, CategoryTheory.Functor.map_comp, hr_hom,
          AbstractFlipGroupoid.ofWord_cons]
        congr 1
      · rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with ⟨h1, h2, h3, h4, h5, h6, -⟩
        rw [evalRatAmbientWord_cons, LinearMap.comp_apply]
        have hstep : (fun s ↦ (rationalSingleFlipOp (ζ ∘ φ) h f)
            ((mapOrientedTriangleEquiv φ).symm s)) =
            rationalSingleFlipOp ζ h_φ (fun s ↦ f ((mapOrientedTriangleEquiv φ).symm s)) := by
          ext s
          let t₀ := (mapOrientedTriangleEquiv φ).symm s
          have hs_eq : s = mapOrientedTriangle φ t₀ :=
            ((mapOrientedTriangleEquiv φ).apply_symm_apply s).symm
          have ht₀_symm : (mapOrientedTriangleEquiv φ).symm (mapOrientedTriangle φ t₀) = t₀ :=
            (mapOrientedTriangleEquiv φ).symm_apply_apply t₀
          rw [hs_eq, ht₀_symm,
            rationalSingleFlipOp_eq_quad ζ hζ h_φ (mapStrictTriangulation_isFlipPair φ hp)
              (φ.injective.ne h1) (φ.injective.ne h2) (φ.injective.ne h3)
              (φ.injective.ne h4) (φ.injective.ne h5) (φ.injective.ne h6),
            rationalSingleFlipOp_eq_quad (ζ ∘ φ) (hζ.comp φ.injective) h hp
              h1 h2 h3 h4 h5 h6,
            rationalQuadOp_pullback φ ζ a b c d h1 h2 h3 h4 h5 h6 f t₀]
        rw [← hstep, hr_op, evalRatAmbientWord_cons, LinearMap.comp_apply]
  obtain ⟨w_φ, hw_hom, hw_op⟩ := hpull_word w
  have hlhs : ((AbstractFlipGroupoid.mapPermFunctor φ hφ ⋙ rationalFieldRepFunctor ζ hζ).map
      (AbstractFlipGroupoid.ofWord w)).val = rationalWordMatrixProduct ζ w_φ :=
    (congrArg (fun k : (⟨objMap H⟩ : AbstractFlipGroupoid n outer₂) ⟶ ⟨objMap H⟩ ↦
      ((rationalFieldRepFunctor ζ hζ).map k).val) hw_hom).trans
      (rationalFieldRepFunctor_ofWord_val ζ hζ w_φ)
  rw [hlhs, rationalFieldRepFunctor_ofWord_val (ζ ∘ φ) (hζ.comp φ.injective) w,
    rationalWordMatrixProduct_eq_matOfAmbientOp ζ hζ w_φ,
    rationalWordMatrixProduct_eq_matOfAmbientOp (ζ ∘ φ) (hζ.comp φ.injective) w]
  have hmem_iff : ∀ t, mapOrientedTriangle φ t ∈ (objMap H).tri.tris ↔ t ∈ H.tri.tris := fun t ↦ by
    simp only [objMap, mapStrictTriangulation_tris, Finset.mem_map, Equiv.toEmbedding_apply,
      mapOrientedTriangleEquiv_apply]
    exact ⟨fun ⟨t₀, ht₀, heq⟩ ↦ (mapOrientedTriangleEquiv φ).injective heq ▸ ht₀,
      fun ht ↦ ⟨t, ht, rfl⟩⟩
  have hind_push : ∀ t, (fun s ↦ triBasisInd K t ((mapOrientedTriangleEquiv φ).symm s)) =
      triBasisInd K (mapOrientedTriangle φ t) := fun t ↦ by
    ext s
    simp only [triBasisInd_def, Equiv.symm_apply_eq]
    rfl
  constructor
  · intro heq1
    ext r c
    let tc := (triBasisEquiv H c).1
    let tr := (triBasisEquiv H r).1
    let c' := (triBasisEquiv (objMap H)).symm ⟨mapOrientedTriangle φ tc,
      (hmem_iff tc).mpr (triBasisEquiv H c).2⟩
    let r' := (triBasisEquiv (objMap H)).symm ⟨mapOrientedTriangle φ tr,
      (hmem_iff tr).mpr (triBasisEquiv H r).2⟩
    have hc' : (triBasisEquiv (objMap H) c').1 = mapOrientedTriangle φ tc :=
      congrArg Subtype.val ((triBasisEquiv (objMap H)).apply_symm_apply _)
    have hr' : (triBasisEquiv (objMap H) r').1 = mapOrientedTriangle φ tr :=
      congrArg Subtype.val ((triBasisEquiv (objMap H)).apply_symm_apply _)
    have hval := congrFun (congrFun heq1 r') c'
    dsimp only [matOfAmbientOp_def] at hval ⊢
    rw [hc', hr', ← hind_push tc, hw_op] at hval
    have hrc_iff : r' = c' ↔ r = c := by
      constructor
      · intro h
        have hsub := congrArg (fun k ↦ (triBasisEquiv (objMap H) k).1) h
        rw [hr', hc'] at hsub
        exact (triBasisEquiv H).injective
          (Subtype.ext ((mapOrientedTriangleEquiv φ).injective hsub))
      · rintro rfl; rfl
    rw [hval, Matrix.one_apply, Matrix.one_apply]
    simp [hrc_iff]
  · intro heq0
    ext r' c'
    let sc := (triBasisEquiv (objMap H) c').1
    let sr := (triBasisEquiv (objMap H) r').1
    let tc := (mapOrientedTriangleEquiv φ).symm sc
    let tr := (mapOrientedTriangleEquiv φ).symm sr
    have hsc : mapOrientedTriangle φ tc = sc := (mapOrientedTriangleEquiv φ).apply_symm_apply sc
    have hsr : mapOrientedTriangle φ tr = sr := (mapOrientedTriangleEquiv φ).apply_symm_apply sr
    let c := (triBasisEquiv H).symm ⟨tc, (hmem_iff tc).mp (hsc ▸ (triBasisEquiv (objMap H) c').2)⟩
    let r := (triBasisEquiv H).symm ⟨tr, (hmem_iff tr).mp (hsr ▸ (triBasisEquiv (objMap H) r').2)⟩
    have hc : (triBasisEquiv H c).1 = tc :=
      congrArg Subtype.val ((triBasisEquiv H).apply_symm_apply _)
    have hr : (triBasisEquiv H r).1 = tr :=
      congrArg Subtype.val ((triBasisEquiv H).apply_symm_apply _)
    have hval := congrFun (congrFun heq0 r) c
    dsimp only [matOfAmbientOp_def] at hval ⊢
    rw [hc, hr, ← hw_op, hind_push tc, hsc, hsr] at hval
    have hrc_iff : r = c ↔ r' = c' := by
      constructor
      · intro h
        have hsub := congrArg (fun k ↦ mapOrientedTriangle φ (triBasisEquiv H k).1) h
        rw [hr, hc, hsr, hsc] at hsub
        exact (triBasisEquiv (objMap H)).injective (Subtype.ext hsub)
      · rintro rfl; rfl
    rw [hval, Matrix.one_apply, Matrix.one_apply]
    simp [hrc_iff]

private lemma mapPermHom_rationalFieldRep_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H : FlipTriangulation n (stdOuter n)}
    (g : (⟨H⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H⟩) :
    ((rationalFieldRepFunctor ζ hζ).map (mapPermHom σ g)).val = 1 ↔
      ((rationalFieldRepFunctor (ζ ∘ coloringPerm n σ)
        (hζ.comp (coloringPerm n σ).injective)).map g).val = 1 :=
  mapPermFunctor_rationalFieldRep_eq_one_iff (coloringPerm n σ) (coloringPerm_stdOuter n σ) ζ hζ g

private lemma rationalFieldRepFunctor_sandwich_val {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ H₃ H₄ : FlipTriangulation n outer}
    (h₁ : H₁ = H₂) (k : (⟨H₂⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H₃⟩) (h₂ : H₃ = H₄) :
    ((rationalFieldRepFunctor ζ hζ).map (eqToHomFlip h₁ ≫ k ≫ eqToHomFlip h₂)).val =
      ((rationalFieldRepFunctor ζ hζ).map k).val := by
  subst h₁ h₂
  simp [eqToHomFlip_refl]

/-- Explicit 6-flip quad list for $\sigma_0^2$ on $n = 2$ at the standard base triangulation. -/
private def sigma0SqQuads : List (Quad (2 + 3)) :=
  [(1, 2, 4, 3), (0, 1, 3, 4), (2, 0, 4, 3), (1, 2, 3, 4), (0, 1, 4, 3), (2, 0, 3, 4)]

private lemma elemQuads_two_zero_eq :
    elemQuads 2 0 ++ (elemQuads 2 0).map
        (mapQuad (coloringPerm 2 (TauCeti.BraidGroup.transposition 0)⁻¹)) =
      sigma0SqQuads := by
  have hcp : ⇑(coloringPerm 2 (TauCeti.BraidGroup.transposition 0)⁻¹) =
      ⇑(Equiv.swap (3 : Fin 5) 4) := by
    rw [transposition_inv_eq, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 1)]
    ext x; fin_cases x <;> decide
  rw [hcp]
  decide

private lemma evalRatQuadOpList_sigma0Sq {K : Type*} [Field K] (ζ : Fin (2 + 3) → K)
    (hζ : Function.Injective ζ) :
    evalRatQuadOpList ζ sigma0SqQuads
        (triBasisInd K (stdBaseTriAt 2 (.inl ())))
        (stdBaseTriAt 2 (.inr (.inl 0))) ≠ 0 := by
  have htc : stdBaseTriAt 2 (.inl ()) =
      OrientedTriangle.mk 0 1 3 (by decide) (by decide) (by decide) := rfl
  have htr : stdBaseTriAt 2 (.inr (.inl 0)) =
      OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide) := rfl
  rw [htc, htr]
  dsimp only [sigma0SqQuads, evalRatQuadOpList]
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide)]
  dsimp only [LinearMap.comp_apply, LinearMap.id_apply, rationalQuadOp_apply, triBasisInd_def]
  simp only [orientedTriangle_mk_eq_mk_iff, Fin.isValue, Fin.reduceEq,
    and_self, and_true, and_false, or_self, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  repeat first
    | refine mul_ne_zero ?_ ?_
    | refine div_ne_zero ?_ ?_
    | exact sub_ne_zero.mpr (hζ.ne (by decide))

attribute [irreducible] evalRatQuadOpList

private lemma colBraidToFlipGroupoidStd_sigma0_sq :
    ∃ (hH : mapPermFlipTriangulation (TauCeti.BraidGroup.transposition (n := 2) 0)⁻¹
          (mapPermFlipTriangulation (TauCeti.BraidGroup.transposition (n := 2) 0)⁻¹
            (stdBaseFlipTriangulation 2)) =
        stdBaseFlipTriangulation 2),
      (colBraidToFlipGroupoidStd 2).map
        (pureBraidEnd (1 : ColoredBraidGroupoid 2)
          ((TauCeti.BraidGroup.sigma 0) ^ 2)
          (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)) =
      eqToHomFlip (baseFlipTriangulation_one_eq 2) ≫
        (((elemTrace 2 0).append
            ((elemTrace 2 0).mapPerm (TauCeti.BraidGroup.transposition 0)⁻¹)).castEnd hH).toHom ≫
        eqToHomFlip (baseFlipTriangulation_one_eq 2).symm := by
  let s0 := TauCeti.BraidGroup.transposition (n := 2) 0
  have hH : mapPermFlipTriangulation s0⁻¹
      (mapPermFlipTriangulation s0⁻¹ (stdBaseFlipTriangulation 2)) =
      stdBaseFlipTriangulation 2 := by
    rw [transposition_inv_eq, ← mapPermFlipTriangulation_mul,
      TauCeti.BraidGroup.transposition_mul_self, mapPermFlipTriangulation_one]
  refine ⟨hH, ?_⟩
  have hpair : braidToFlipPair 2 ((TauCeti.BraidGroup.sigma 0) ^ 2) =
      genPair 2 0 * genPair 2 0 := by
    rw [sq, map_mul, braidToFlipPair_sigma]
  have hm := FlipBraidPair.hom_eq_of_eq hpair
  change ((colBraidToFlipGroupoidStd 2).map
      (pureBraidEnd (1 : ColoredBraidGroupoid 2) ((TauCeti.BraidGroup.sigma 0) ^ 2)
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)) :
      (⟨baseFlipTriangulation 2 1⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) ⟶
        ⟨baseFlipTriangulation 2 1⟩) = _
  rw [colBraidToFlipGroupoidStd_map]
  dsimp only [pureBraidEnd]
  rw [mapPermHom_congr (ColoredBraidGroupoid.one_coloring (n := 2)),
    mapPermHom_one, hm, FlipBraidPair.mul_hom,
    GlobalQuadTrace.toHom_castEnd, GlobalQuadTrace.toHom_append, toHom_mapPerm_eq]
  dsimp only [genPair_def, eqToHomFlip_def]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  have h_eqs : ∀ {X A B C Y : FlipTriangulation 2 (stdOuter 2)}
      (h1 : X = A) (h2 : A = B)
      (h3 : (⟨B⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) = ⟨C⟩)
      (h4 : C = Y)
      (h5 : (⟨X⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) = ⟨Y⟩),
      eqToHomFlip h1 ≫ eqToHomFlip h2 ≫ eqToHom h3 ≫ eqToHomFlip h4 = eqToHom h5 := by
    rintro X _ _ C _ rfl rfl h3 rfl _
    have hXC : X = C := congrArg AbstractFlipGroupoid.val h3
    subst hXC
    simp only [eqToHomFlip_refl, eqToHom_refl, Category.id_comp]
  exact h_eqs _ _ _ _ _

/-- Non-triviality of `pureBraidRationalFieldHom` on the elementary pure braid $\sigma_0^2 \in PB_2$
over every field $K$, injective outer boundary `outer`, injective $\zeta : \mathrm{Fin}\,5 \to K$,
and coloring `c`. -/
theorem pureBraidRationalFieldHom_sigma_sq_ne_one (outer : Fin 3 → Fin 5)
    (h_outer : Function.Injective outer) {K : Type*} [Field K]
    (ζ : Fin 5 → K) (hζ : Function.Injective ζ) (c : ColoredBraidGroupoid 2) :
    pureBraidRationalFieldHom 2 outer h_outer ζ hζ c
      ⟨(TauCeti.BraidGroup.sigma 0) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0⟩ ≠ 1 := by
  have hstd_ne : ∀ (ζ₀ : Fin (2 + 3) → K) (hζ₀ : Function.Injective ζ₀),
      ((colBraidRationalFieldRepStd 2 ζ₀ hζ₀).map
        (pureBraidEnd (1 : ColoredBraidGroupoid 2)
          ((TauCeti.BraidGroup.sigma 0) ^ 2)
          (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0))).val ≠ 1 := by
    intro ζ₀ hζ₀ heq1
    obtain ⟨hH, hmap⟩ := colBraidToFlipGroupoidStd_sigma0_sq
    let tr_closed := ((elemTrace 2 0).append
      ((elemTrace 2 0).mapPerm (TauCeti.BraidGroup.transposition 0)⁻¹)).castEnd hH
    have htr_eq1 : ((rationalFieldRepFunctor ζ₀ hζ₀).map tr_closed.toHom).val = 1 := by
      rw [← rationalFieldRepFunctor_sandwich_val ζ₀ hζ₀ (baseFlipTriangulation_one_eq 2)
        tr_closed.toHom (baseFlipTriangulation_one_eq 2).symm]
      exact (congrArg (fun k : (⟨baseFlipTriangulation 2 1⟩ :
          AbstractFlipGroupoid 2 (stdOuter 2)) ⟶ ⟨baseFlipTriangulation 2 1⟩ ↦
        ((rationalFieldRepFunctor ζ₀ hζ₀).map k).val) hmap.symm).trans heq1
    rw [(evalRatQuadOpList_trace ζ₀ hζ₀ tr_closed).2] at htr_eq1
    let H₀ := stdBaseFlipTriangulation 2
    let tc := stdBaseTriAt 2 (.inl ())
    let tr := stdBaseTriAt 2 (.inr (.inl 0))
    have htc_in : tc ∈ H₀.tri.tris :=
      Finset.mem_map.mpr ⟨.inl (), Finset.mem_univ _, rfl⟩
    have htr_in : tr ∈ H₀.tri.tris :=
      Finset.mem_map.mpr ⟨.inr (.inl 0), Finset.mem_univ _, rfl⟩
    obtain ⟨c₀, hc₀_sub⟩ := (triBasisEquiv H₀).surjective ⟨tc, htc_in⟩
    obtain ⟨r₀, hr₀_sub⟩ := (triBasisEquiv H₀).surjective ⟨tr, htr_in⟩
    have hc₀ : (triBasisEquiv H₀ c₀).1 = tc := congrArg Subtype.val hc₀_sub
    have hr₀ : (triBasisEquiv H₀ r₀).1 = tr := congrArg Subtype.val hr₀_sub
    have hr_ne_c : r₀ ≠ c₀ := fun hrc ↦ by
      have hsub : (triBasisEquiv H₀ r₀).1 = (triBasisEquiv H₀ c₀).1 := by rw [hrc]
      rw [hr₀, hc₀] at hsub
      exact (stdBaseTriAt_injective 2).ne (by decide) hsub.symm
    have hent := congrFun (congrFun htr_eq1 r₀) c₀
    dsimp only [matOfAmbientOp_def] at hent
    rw [hc₀, hr₀, Matrix.one_apply_ne hr_ne_c, elemQuads_two_zero_eq] at hent
    exact evalRatQuadOpList_sigma0Sq ζ₀ hζ₀ hent
  intro heq
  have hval := congrArg Units.val heq
  let ψ := (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).1
  have hψ := (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).2
  let g_c : (⟨baseFlipTriangulation 2 c⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) ⟶
      ⟨baseFlipTriangulation 2 c⟩ :=
    (colBraidToFlipGroupoidStd 2).map
      (pureBraidEnd c ((TauCeti.BraidGroup.sigma 0) ^ 2)
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0))
  have hval_ψ : ((AbstractFlipGroupoid.mapPermFunctor ψ hψ ⋙ rationalFieldRepFunctor ζ hζ).map
      g_c).val = 1 := hval
  have hval_c : ((rationalFieldRepFunctor (ζ ∘ ψ) (hζ.comp ψ.injective)).map g_c).val = 1 :=
    (mapPermFunctor_rationalFieldRep_eq_one_iff ψ hψ ζ hζ g_c).mp hval_ψ
  -- Now reduce coloring `c` to coloring `1` via `permFlipFunctor 2 c.coloring`.
  let g_one := (braidToFlipPair 2 ((TauCeti.BraidGroup.sigma 0) ^ 2)).hom ≫
    eqToHomFlip (by
      rw [braidToFlipPair_perm, TauCeti.BraidGroup.mem_pureSubgroup.mp
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0), inv_one, mapPermFlipTriangulation_one])
  have hg_one : g_one = (braidToFlipPair 2 ((TauCeti.BraidGroup.sigma 0) ^ 2)).hom ≫
    eqToHomFlip (by
      rw [braidToFlipPair_perm, TauCeti.BraidGroup.mem_pureSubgroup.mp
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0), inv_one,
        mapPermFlipTriangulation_one]) := rfl
  have hc_all : ∀ c' : ColoredBraidGroupoid 2,
      ((colBraidToFlipGroupoidStd 2).map
        (pureBraidEnd c' ((TauCeti.BraidGroup.sigma 0) ^ 2)
          (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)) :
        (⟨baseFlipTriangulation 2 c'⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) ⟶
          ⟨baseFlipTriangulation 2 c'⟩) =
      eqToHomFlip (baseFlipTriangulation_def 2 c') ≫
        mapPermHom c'.coloring g_one ≫
        eqToHomFlip (baseFlipTriangulation_def 2 c').symm := by
    intro c'
    rw [colBraidToFlipGroupoidStd_map]
    dsimp only [pureBraidEnd]
    rw [hg_one, mapPermHom_comp, mapPermHom_eqToHomFlip]
    simp only [eqToHomFlip_def, Category.assoc, eqToHom_trans]; rfl
  have hc_map : g_c =
      eqToHomFlip (baseFlipTriangulation_def 2 c) ≫
        mapPermHom c.coloring g_one ≫
        eqToHomFlip (baseFlipTriangulation_def 2 c).symm := hc_all c
  let g_1 : (⟨baseFlipTriangulation 2 1⟩ : AbstractFlipGroupoid 2 (stdOuter 2)) ⟶
      ⟨baseFlipTriangulation 2 1⟩ :=
    (colBraidToFlipGroupoidStd 2).map
      (pureBraidEnd 1 ((TauCeti.BraidGroup.sigma 0) ^ 2)
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0))
  have h1_map : g_1 =
      eqToHomFlip (baseFlipTriangulation_def 2 1) ≫
        mapPermHom (1 : ColoredBraidGroupoid 2).coloring g_one ≫
        eqToHomFlip (baseFlipTriangulation_def 2 1).symm := hc_all 1
  rw [hc_map, rationalFieldRepFunctor_sandwich_val] at hval_c
  have hg_one_eq1 :
      ((rationalFieldRepFunctor ((ζ ∘ ψ) ∘ coloringPerm 2 c.coloring)
        ((hζ.comp ψ.injective).comp (coloringPerm 2 c.coloring).injective)).map g_one).val = 1 :=
    (mapPermHom_rationalFieldRep_eq_one_iff c.coloring (ζ ∘ ψ) (hζ.comp ψ.injective) g_one).mp
      hval_c
  have h1_eq1 :
      ((colBraidRationalFieldRepStd 2 ((ζ ∘ ψ) ∘ coloringPerm 2 c.coloring)
        ((hζ.comp ψ.injective).comp (coloringPerm 2 c.coloring).injective)).map
        (pureBraidEnd 1 ((TauCeti.BraidGroup.sigma 0) ^ 2)
          (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0))).val = 1 := by
    change ((rationalFieldRepFunctor ((ζ ∘ ψ) ∘ coloringPerm 2 c.coloring)
      ((hζ.comp ψ.injective).comp (coloringPerm 2 c.coloring).injective)).map g_1).val = 1
    rw [h1_map, rationalFieldRepFunctor_sandwich_val]
    have hfun_eq :
        (((ζ ∘ ψ) ∘ coloringPerm 2 c.coloring) ∘
          coloringPerm 2 (1 : ColoredBraidGroupoid 2).coloring) =
        ((ζ ∘ ψ) ∘ coloringPerm 2 c.coloring) := by
      ext x; simp [ColoredBraidGroupoid.one_coloring, coloringPerm_one_perm]
    have hcast : ∀ (ζ₁ ζ₂ : Fin (2 + 3) → K), ζ₁ = ζ₂ →
        ∀ (h₁ : Function.Injective ζ₁) (h₂ : Function.Injective ζ₂),
          ((rationalFieldRepFunctor ζ₁ h₁).map g_one).val =
            ((rationalFieldRepFunctor ζ₂ h₂).map g_one).val := by
      rintro ζ₁ _ rfl h₁ h₂; rfl
    exact (mapPermHom_rationalFieldRep_eq_one_iff (1 : ColoredBraidGroupoid 2).coloring
      ((ζ ∘ ψ) ∘ coloringPerm 2 c.coloring)
      ((hζ.comp ψ.injective).comp (coloringPerm 2 c.coloring).injective) g_one).mpr
      ((hcast _ _ hfun_eq _ _).trans hg_one_eq1)
  exact hstd_ne _ _ h1_eq1

/-- Non-triviality of `pureBraidOrthogHom` on $\sigma_0^2 \in PB_2$ for every injective outer
boundary `outer`, injective real parameters $\zeta : \mathrm{Fin}\,5 \to \mathbb{R}$, and coloring
`c`. -/
theorem pureBraidOrthogHom_sigma_sq_ne_one (outer : Fin 3 → Fin 5)
    (h_outer : Function.Injective outer) (ζ : Fin 5 → ℝ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid 2) :
    pureBraidOrthogHom 2 outer h_outer ζ hζ c
      ⟨(TauCeti.BraidGroup.sigma 0) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0⟩ ≠ 1 := by
  intro heq
  have hval := congrArg Units.val heq
  let H := ((colBraidToFlipGroupoid 2 outer h_outer).obj c).val
  let g : (⟨H⟩ : AbstractFlipGroupoid 2 outer) ⟶ ⟨H⟩ :=
    (colBraidToFlipGroupoid 2 outer h_outer).map
      (pureBraidEnd c ((TauCeti.BraidGroup.sigma 0) ^ 2)
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0))
  change ((orthogRepFunctor ζ hζ).map g).val = 1 at hval
  have hζc : Function.Injective (Complex.ofReal ∘ ζ) := Complex.ofReal_injective.comp hζ
  have hconj : ((orthogRepFunctor ζ hζ).map g).val =
      orthogGaugeDiagInv ζ H * ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g).val *
        orthogGaugeDiag ζ H := by
    obtain ⟨w, hg_eq⟩ : ∃ w : FlipWord H H, g = AbstractFlipGroupoid.ofWord w :=
      Quotient.inductionOn g fun w ↦ ⟨w, rfl⟩
    rw [hg_eq, orthogRepFunctor_ofWord_val, rationalFieldRepFunctor_ofWord_val]
    exact orthogWordMatrixProduct_eq_gauge_conj ζ hζ w
  rw [hconj] at hval
  have hrat_eq1 : ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g).val = 1 := by
    calc ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g).val
      _ = (orthogGaugeDiag ζ H * orthogGaugeDiagInv ζ H) *
            ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g).val *
            (orthogGaugeDiag ζ H * orthogGaugeDiagInv ζ H) := by
            rw [orthogGaugeDiag_mul_inv ζ hζ H, Matrix.one_mul, Matrix.mul_one]
      _ = orthogGaugeDiag ζ H *
            (orthogGaugeDiagInv ζ H *
              ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g).val *
              orthogGaugeDiag ζ H) *
            orthogGaugeDiagInv ζ H := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hval, Matrix.mul_one, orthogGaugeDiag_mul_inv ζ hζ H]
  exact pureBraidRationalFieldHom_sigma_sq_ne_one outer h_outer (Complex.ofReal ∘ ζ) hζc c
    (Units.ext hrat_eq1)

/-- **Section 2.4 (`main-en.tex` L486)** on `ColoredBraidGroupoid 2`: even on the elementary pure
braid $\sigma_0^2 \in PB_2$, the rational representation matrix $M \in \mathrm{GL}_5(\mathbb{Q})$
is non-orthogonal ($M^{\mathsf{T}} M \neq I_5$). -/
theorem colBraidRationalRep_not_orthogonal (outer : Fin 3 → Fin 5)
    (h_outer : Function.Injective outer) (ζ : Fin 5 → ℚ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid 2) :
    let f := pureBraidEnd c ((TauCeti.BraidGroup.sigma 0) ^ 2)
      (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)
    let M := ((colBraidRationalRep 2 outer h_outer ζ hζ).map f).val
    Mᵀ * M ≠ 1 := by
  dsimp only
  let p : TauCeti.BraidGroup.pureSubgroup 2 :=
    ⟨(TauCeti.BraidGroup.sigma 0) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0⟩
  have hne1 := pureBraidRationalFieldHom_sigma_sq_ne_one outer h_outer ζ hζ c
  have hdiag := (pureBraid_rational_unipotent outer h_outer ζ hζ c p p).2.2.2.2 two_ne_zero
  let M : Matrix (Fin 5) (Fin 5) ℚ := (pureBraidRationalFieldHom 2 outer h_outer ζ hζ c p).val
  have hM_diag : ∀ k : Fin 5, M k k = 1 := hdiag
  change Mᵀ * M ≠ 1
  have hM_ne1 : M ≠ 1 := fun h ↦ hne1 (Units.ext h)
  have hex : ∃ r col : Fin 5, M r col ≠ (1 : Matrix (Fin 5) (Fin 5) ℚ) r col := by
    by_contra hall
    push Not at hall
    exact hM_ne1 (Matrix.ext hall)
  obtain ⟨r, col, hne_rc⟩ := hex
  have hr_ne_c : r ≠ col := fun heq ↦ by
    subst heq; exact hne_rc (by rw [hM_diag r, Matrix.one_apply_eq])
  rw [Matrix.one_apply_ne hr_ne_c] at hne_rc
  intro horth
  have hcc : (Mᵀ * M) col col = 1 := by rw [horth, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hcc
  have hpos_r : 0 < M r col * M r col := mul_self_pos.mpr hne_rc
  have hsum_ge : M col col * M col col + M r col * M r col ≤
      ∑ k : Fin 5, (Mᵀ col k) * M k col := by
    have hsum_eq : ∑ k : Fin 5, (Mᵀ col k) * M k col = ∑ k : Fin 5, M k col * M k col := rfl
    rw [hsum_eq]
    exact Finset.add_le_sum (fun k _ ↦ mul_self_nonneg (M k col))
      (Finset.mem_univ col) (Finset.mem_univ r) hr_ne_c.symm
  rw [hcc, hM_diag col] at hsum_ge
  linarith

/-! ### 3. Section 2.4: Borromean Braid Incompleteness (`main-en.tex` L488--496, Fig. 11) -/

/-- The 3-strand Borromean braid $(\sigma_0 \sigma_1^{-1})^3 \in B_3$, whose closure is the
Borromean rings (`main-en.tex` Figure 11, L488--496). -/
def borromeanBraid : TauCeti.BraidGroup 3 :=
  (TauCeti.BraidGroup.sigma 0 * (TauCeti.BraidGroup.sigma 1)⁻¹) ^ 3

/-- Algebraic commutator identity in `BraidGroup 3`:
$(\sigma_0 \sigma_1^{-1})^3 = \sigma_0^2 \sigma_1^2 \sigma_0^{-2} \sigma_1^{-2}$. -/
theorem borromeanBraid_eq_commutator :
    borromeanBraid =
      (TauCeti.BraidGroup.sigma 0) ^ 2 * (TauCeti.BraidGroup.sigma 1) ^ 2 *
        ((TauCeti.BraidGroup.sigma 0) ^ 2)⁻¹ * ((TauCeti.BraidGroup.sigma 1) ^ 2)⁻¹ := by
  let a := TauCeti.BraidGroup.sigma (n := 3) 0
  let b := TauCeti.BraidGroup.sigma (n := 3) 1
  have hbr : a * b * a = b * a * b := TauCeti.BraidGroup.sigma_braid (Or.inl rfl)
  have hba : b⁻¹ * a = a * b * a⁻¹ * b⁻¹ := by
    calc b⁻¹ * a = b⁻¹ * (a * b * a) * a⁻¹ * b⁻¹ := by group
      _ = b⁻¹ * (b * a * b) * a⁻¹ * b⁻¹ := by rw [hbr]
      _ = a * b * a⁻¹ * b⁻¹ := by group
  change (a * b⁻¹) ^ 3 = a ^ 2 * b ^ 2 * (a ^ 2)⁻¹ * (b ^ 2)⁻¹
  calc (a * b⁻¹) ^ 3
    _ = a * (b⁻¹ * a) * (b⁻¹ * a) * b⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
    _ = a * (a * b * a⁻¹ * b⁻¹) * (a * b * a⁻¹ * b⁻¹) * b⁻¹ := by rw [hba]
    _ = a ^ 2 * b * a⁻¹ * (b⁻¹ * a) * b * a⁻¹ * b⁻¹ * b⁻¹ := by simp only [sq]; group
    _ = a ^ 2 * b * a⁻¹ * (a * b * a⁻¹ * b⁻¹) * b * a⁻¹ * b⁻¹ * b⁻¹ := by rw [hba]
    _ = a ^ 2 * b ^ 2 * (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by simp only [sq]; group

/-- `borromeanBraid` is a pure braid in `TauCeti.BraidGroup.pureSubgroup 3`. -/
theorem borromeanBraid_mem_pureSubgroup :
    borromeanBraid ∈ TauCeti.BraidGroup.pureSubgroup 3 := by
  rw [borromeanBraid_eq_commutator]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)
        (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 1))
      (Subgroup.inv_mem _ (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)))
    (Subgroup.inv_mem _ (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 1))

private def sl2Gen (i : Fin 2) : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  if i = 0 then
    ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]], by decide, by decide⟩
  else
    ⟨Matrix.of ![![1, 0], ![-1, 1]], Matrix.of ![![1, 0], ![1, 1]], by decide, by decide⟩

/-- `borromeanBraid` is a nontrivial element of `TauCeti.BraidGroup 3` (`borromeanBraid ≠ 1`). -/
theorem borromeanBraid_ne_one : borromeanBraid ≠ 1 := by
  let ρ : TauCeti.BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    TauCeti.BraidGroup.lift sl2Gen
      (fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij)
      (fun {i j} _ ↦ by
        fin_cases i <;> fin_cases j <;> apply Units.ext <;> decide)
  intro h1
  have himg := congrArg (fun g ↦ (ρ g).val 0 1) h1
  dsimp only [borromeanBraid] at himg
  rw [map_pow, map_mul, map_inv, map_one, TauCeti.BraidGroup.lift_sigma,
    TauCeti.BraidGroup.lift_sigma] at himg
  have hcalc : (((sl2Gen 0 * (sl2Gen 1)⁻¹) ^ 3).val 0 1 : ℤ) = 8 := by decide
  have hone : ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).val 0 1 : ℤ) = 0 := rfl
  rw [hcalc, hone] at himg
  omega

/-- **Section 2.4 (`main-en.tex` L495--496)**: incompleteness of $f_{n+3}$ — the nontrivial
Borromean pure braid maps to the $7 \times 7$ identity matrix over every field $K$, injective
outer boundary `outer`, injective parameters $\zeta : \mathrm{Fin}\,6 \to K$, and coloring `c`. -/
theorem pureBraidRationalFieldHom_borromean_eq_one (outer : Fin 3 → Fin 6)
    (h_outer : Function.Injective outer) {K : Type*} [Field K]
    (ζ : Fin 6 → K) (hζ : Function.Injective ζ) (c : ColoredBraidGroupoid 3) :
    pureBraidRationalFieldHom 3 outer h_outer ζ hζ c
      ⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ = 1 := by
  let p0 : TauCeti.BraidGroup.pureSubgroup 3 :=
    ⟨(TauCeti.BraidGroup.sigma 0) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0⟩
  let p1 : TauCeti.BraidGroup.pureSubgroup 3 :=
    ⟨(TauCeti.BraidGroup.sigma 1) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 1⟩
  have hsub : (⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ :
      TauCeti.BraidGroup.pureSubgroup 3) = p0 * p1 * p0⁻¹ * p1⁻¹ :=
    Subtype.ext borromeanBraid_eq_commutator
  let Φ := pureBraidRationalFieldHom 3 outer h_outer ζ hζ c
  have hcomm : Φ p0 * Φ p1 = Φ p1 * Φ p0 :=
    Units.ext (pureBraid_rational_unipotent outer h_outer ζ hζ c p0 p1).2.2.2.1
  change Φ ⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ = 1
  rw [hsub, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
  group

/-- Rational (`ℚ`) specialization of `pureBraidRationalFieldHom_borromean_eq_one`
(`main-en.tex` L495--496). -/
theorem pureBraidRationalHom_borromean_eq_one (outer : Fin 3 → Fin 6)
    (h_outer : Function.Injective outer) (ζ : Fin 6 → ℚ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid 3) :
    pureBraidRationalHom 3 outer h_outer ζ hζ c
      ⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ = 1 :=
  pureBraidRationalFieldHom_borromean_eq_one outer h_outer ζ hζ c

/-- **Section 2.4 (`main-en.tex` L495--496)**: incompleteness of $f'_{n+3}$ — the nontrivial
Borromean pure braid maps to the $7 \times 7$ identity matrix under `pureBraidOrthogHom` for every
injective `outer`, injective real parameters $\zeta : \mathrm{Fin}\,6 \to \mathbb{R}$, and coloring
`c`. -/
theorem pureBraidOrthogHom_borromean_eq_one (outer : Fin 3 → Fin 6)
    (h_outer : Function.Injective outer) (ζ : Fin 6 → ℝ) (hζ : Function.Injective ζ)
    (c : ColoredBraidGroupoid 3) :
    pureBraidOrthogHom 3 outer h_outer ζ hζ c
      ⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ = 1 := by
  let p0 : TauCeti.BraidGroup.pureSubgroup 3 :=
    ⟨(TauCeti.BraidGroup.sigma 0) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0⟩
  let p1 : TauCeti.BraidGroup.pureSubgroup 3 :=
    ⟨(TauCeti.BraidGroup.sigma 1) ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 1⟩
  have hsub : (⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ :
      TauCeti.BraidGroup.pureSubgroup 3) = p0 * p1 * p0⁻¹ * p1⁻¹ :=
    Subtype.ext borromeanBraid_eq_commutator
  let Φ := pureBraidOrthogHom 3 outer h_outer ζ hζ c
  have hcomm : Φ p0 * Φ p1 = Φ p1 * Φ p0 :=
    Units.ext (pureBraid_orthog_unipotent outer h_outer ζ hζ c p0 p1).2.2.2.1
  change Φ ⟨borromeanBraid, borromeanBraid_mem_pureSubgroup⟩ = 1
  rw [hsub, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
  group

/-! ### 4. Appendix B: Pure Braids $b_{\zeta_4 \zeta_7}$ and $b_{\zeta_5 \zeta_6}$ on $n = 4$ -/

/-- Pure braid generator $b_{\zeta_4 \zeta_7} = \sigma_0^{-1} \sigma_1^{-1} \sigma_2^2 \sigma_1
\sigma_0 \in B_4$ linking the outer pair of interior strands `(4, 7)` (`main-en.tex` L607--621). -/
def appBPureBraid47 : TauCeti.BraidGroup 4 :=
  (TauCeti.BraidGroup.sigma 0)⁻¹ * (TauCeti.BraidGroup.sigma 1)⁻¹ *
    (TauCeti.BraidGroup.sigma 2) ^ 2 * TauCeti.BraidGroup.sigma 1 * TauCeti.BraidGroup.sigma 0

/-- Pure braid generator $b_{\zeta_5 \zeta_6} = \sigma_1^2 \in B_4$ linking the nested inner pair
of interior strands `(5, 6)` (`main-en.tex` L607, L828--830). -/
def appBPureBraid56 : TauCeti.BraidGroup 4 :=
  (TauCeti.BraidGroup.sigma 1) ^ 2

/-- Both `appBPureBraid47` and `appBPureBraid56` belong to `TauCeti.BraidGroup.pureSubgroup 4`. -/
theorem appBPureBraids_mem_pureSubgroup :
    appBPureBraid47 ∈ TauCeti.BraidGroup.pureSubgroup 4 ∧
      appBPureBraid56 ∈ TauCeti.BraidGroup.pureSubgroup 4 := by
  refine ⟨?_, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 1⟩
  rw [TauCeti.BraidGroup.mem_pureSubgroup, appBPureBraid47]
  have hs2 : TauCeti.BraidGroup.permHom 4 ((TauCeti.BraidGroup.sigma 2) ^ 2) = 1 :=
    TauCeti.BraidGroup.mem_pureSubgroup.mp (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 2)
  simp only [map_mul, map_inv, hs2, TauCeti.BraidGroup.permHom_sigma, transposition_inv_eq,
    mul_one]
  rw [mul_assoc (TauCeti.BraidGroup.transposition 0) (TauCeti.BraidGroup.transposition 1)
      (TauCeti.BraidGroup.transposition 1),
    TauCeti.BraidGroup.transposition_mul_self, mul_one,
    TauCeti.BraidGroup.transposition_mul_self]

/-- Both `appBPureBraid47` and `appBPureBraid56` are nontrivial braids in `BraidGroup 4`. -/
theorem appBPureBraids_ne_one :
    appBPureBraid47 ≠ 1 ∧ appBPureBraid56 ≠ 1 := by
  refine ⟨fun h1 ↦ ?_, by simp [appBPureBraid56]⟩
  have hexp := congrArg (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1))) h1
  simp only [appBPureBraid47, map_mul, map_inv, map_pow, map_one,
    TauCeti.BraidGroup.exponentSum_sigma] at hexp
  have hval : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) ^ 2) : ℤ) = 0 := by
    have h2 : (Multiplicative.ofAdd (1 : ℤ))⁻¹ * (Multiplicative.ofAdd (1 : ℤ))⁻¹ *
        Multiplicative.ofAdd (1 : ℤ) ^ 2 * Multiplicative.ofAdd (1 : ℤ) *
        Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd (1 : ℤ) ^ 2 := by group
    rw [h2] at hexp
    exact congrArg Multiplicative.toAdd hexp
  simp at hval

/-- **Appendix B (`main-en.tex` L604)**: the pure braid relation $b_{ij} b_{kl} = b_{kl} b_{ij}$
($i < k < l < j$) holds for `appBPureBraid47` and `appBPureBraid56` in `TauCeti.BraidGroup 4`. -/
theorem appBPureBraids_commute :
    appBPureBraid47 * appBPureBraid56 = appBPureBraid56 * appBPureBraid47 := by
  let s0 := TauCeti.BraidGroup.sigma (n := 4) 0
  let s1 := TauCeti.BraidGroup.sigma (n := 4) 1
  let s2 := TauCeti.BraidGroup.sigma (n := 4) 2
  have hb01 : s0 * s1 * s0 = s1 * s0 * s1 := TauCeti.BraidGroup.sigma_braid (Or.inl rfl)
  have hc02 : s0 * s2 = s2 * s0 := TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have hconj1 : s0 * s1 * s0⁻¹ = s1⁻¹ * s0 * s1 := by
    calc s0 * s1 * s0⁻¹ = s1⁻¹ * (s1 * s0 * s1) * s0⁻¹ := by group
      _ = s1⁻¹ * (s0 * s1 * s0) * s0⁻¹ := by rw [hb01]
      _ = s1⁻¹ * s0 * s1 := by group
  have hconj_sq : s1 * s0 * s1 ^ 2 * s0⁻¹ * s1⁻¹ = s0 ^ 2 := by
    calc s1 * s0 * s1 ^ 2 * s0⁻¹ * s1⁻¹
      _ = s1 * (s0 * s1 * s0⁻¹) * (s0 * s1 * s0⁻¹) * s1⁻¹ := by simp only [sq]; group
      _ = s1 * (s1⁻¹ * s0 * s1) * (s1⁻¹ * s0 * s1) * s1⁻¹ := by rw [hconj1]
      _ = s0 ^ 2 := by simp only [sq]; group
  have hs02_sq : s2 ^ 2 * s0 ^ 2 = s0 ^ 2 * s2 ^ 2 := by
    simp only [sq]
    calc (s2 * s2) * (s0 * s0) = s2 * (s2 * s0) * s0 := by group
      _ = s2 * (s0 * s2) * s0 := by rw [← hc02]
      _ = (s2 * s0) * (s2 * s0) := by group
      _ = (s0 * s2) * (s0 * s2) := by rw [← hc02]
      _ = s0 * (s2 * s0) * s2 := by group
      _ = s0 * (s0 * s2) * s2 := by rw [← hc02]
      _ = (s0 * s0) * (s2 * s2) := by group
  let g := s1 * s0
  have hg47 : g * appBPureBraid47 * g⁻¹ = s2 ^ 2 := by
    dsimp only [g, appBPureBraid47, s0, s1, s2]; simp only [sq]; group
  have hg56 : g * appBPureBraid56 * g⁻¹ = s0 ^ 2 := by
    simpa only [g, appBPureBraid56, s0, s1, _root_.mul_inv_rev, mul_assoc] using hconj_sq
  calc appBPureBraid47 * appBPureBraid56
    _ = g⁻¹ * ((g * appBPureBraid47 * g⁻¹) * (g * appBPureBraid56 * g⁻¹)) * g := by group
    _ = g⁻¹ * (s2 ^ 2 * s0 ^ 2) * g := by rw [hg47, hg56]
    _ = g⁻¹ * (s0 ^ 2 * s2 ^ 2) * g := by rw [hs02_sq]
    _ = g⁻¹ * ((g * appBPureBraid56 * g⁻¹) * (g * appBPureBraid47 * g⁻¹)) * g := by
          rw [hg47, hg56]
    _ = appBPureBraid56 * appBPureBraid47 := by group

/-- **Appendix B (`main-en.tex` L815--959)**: the $9 \times 9$ complex-orthogonal matrices
$A_{b_{47}}$ and $A_{b_{56}}$ for $\zeta_i = i$ (`stdRealParams 4`) commute, are complex
orthogonal, have determinant $1$, have $1$s on the main diagonal, and satisfy
$(A_{b_{47}} - I_9)(A_{b_{56}} - I_9) = 0$. -/
theorem appBPureBraids_orthog_props :
    let p47 : TauCeti.BraidGroup.pureSubgroup 4 :=
      ⟨appBPureBraid47, appBPureBraids_mem_pureSubgroup.1⟩
    let p56 : TauCeti.BraidGroup.pureSubgroup 4 :=
      ⟨appBPureBraid56, appBPureBraids_mem_pureSubgroup.2⟩
    let A47 := (pureBraidOrthogHom 4 (stdOuter 4) (stdOuter_injective 4)
      (stdRealParams 4) (stdRealParams_injective 4) 1 p47).val
    let A56 := (pureBraidOrthogHom 4 (stdOuter 4) (stdOuter_injective 4)
      (stdRealParams 4) (stdRealParams_injective 4) 1 p56).val
    A47 * A56 = A56 * A47 ∧
    (A47 - 1) * (A56 - 1) = 0 ∧
    A47.det = 1 ∧ A56.det = 1 ∧
    (∀ k : Fin 9, A47 k k = 1 ∧ A56 k k = 1) ∧
    A47ᵀ * A47 = 1 ∧ A56ᵀ * A56 = 1 := by
  let p47 : TauCeti.BraidGroup.pureSubgroup 4 :=
    ⟨appBPureBraid47, appBPureBraids_mem_pureSubgroup.1⟩
  let p56 : TauCeti.BraidGroup.pureSubgroup 4 :=
    ⟨appBPureBraid56, appBPureBraids_mem_pureSubgroup.2⟩
  obtain ⟨h12, _, hd47, hcomm, hdiag47, horth47⟩ :=
    pureBraid_orthog_unipotent (stdOuter 4) (stdOuter_injective 4)
      (stdRealParams 4) (stdRealParams_injective 4) 1 p47 p56
  obtain ⟨_, _, hd56, _, hdiag56, horth56⟩ :=
    pureBraid_orthog_unipotent (stdOuter 4) (stdOuter_injective 4)
      (stdRealParams 4) (stdRealParams_injective 4) 1 p56 p47
  exact ⟨hcomm, h12, hd47, hd56, fun k ↦ ⟨hdiag47 k, hdiag56 k⟩, horth47, horth56⟩

/-! ### 5. Repaired 5-Factor Korepanov Pentagon and Case-1 Errata Counterexamples -/

/-- Repaired $3 \times 3$ Korepanov pentagon equation (`eq:pentagon_korep`, `main-en.tex`
L379--404), where the rightmost factor uses indices $(1, 2, 4, 5)$ (`0`-indexed `(0, 1, 3, 4)`,
matching Appendix A `main-en.tex` L594--596) rather than the misprinted `2345` in `L400,402`. -/
theorem korepanov_pentagon_3x3_repaired {z : Fin 5 → ℝ}
    (hz : z 4 < z 3 ∧ z 3 < z 2 ∧ z 2 < z 1 ∧ z 1 < z 0) :
    let c1234 := cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3)))
    let s1234 := cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3)))
    let c1245 := cSqrtRat (((z 0 - z 4) * (z 1 - z 3)) / ((z 0 - z 3) * (z 1 - z 4)))
    let s1245 := cSqrtRat (((z 0 - z 1) * (z 3 - z 4)) / ((z 0 - z 3) * (z 1 - z 4)))
    appAMatrix2 z * Matrix.of ![![c1234, -s1234, 0], ![s1234, c1234, 0], ![0, 0, 1]] =
      appAMatrix5 z * appAMatrix4 z *
        Matrix.of ![![c1245, 0, s1245], ![0, 1, 0], ![-s1245, 0, c1245]] := by
  dsimp only
  let P12 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  have h1 : Matrix.of
      ![![cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3))),
          -cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3))), 0],
        ![cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3))),
          cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3))), 0],
        ![0, 0, 1]] = appAMatrix1 z * P12 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [appAMatrix1_def, P12, Matrix.mul_apply, Fin.sum_univ_three]
  have h3 : Matrix.of
      ![![cSqrtRat (((z 0 - z 4) * (z 1 - z 3)) / ((z 0 - z 3) * (z 1 - z 4))), 0,
          cSqrtRat (((z 0 - z 1) * (z 3 - z 4)) / ((z 0 - z 3) * (z 1 - z 4)))],
        ![0, 1, 0],
        ![-cSqrtRat (((z 0 - z 1) * (z 3 - z 4)) / ((z 0 - z 3) * (z 1 - z 4))), 0,
          cSqrtRat (((z 0 - z 4) * (z 1 - z 3)) / ((z 0 - z 3) * (z 1 - z 4)))]] =
      appAMatrix3 z * P12 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [appAMatrix3_def, P12, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h1, h3, ← Matrix.mul_assoc (appAMatrix2 z), appA_pentagon_eq hz, Matrix.mul_assoc]

/-- **Erratum witness (`main-en.tex:400,402`, `eq:pentagon_korep`)**: at the strictly decreasing
assignment $z = (5, 4, 3, 2, 1)$, replacing $\varphi_{1245}$ by the misprinted $\varphi_{2345}$ in
the rightmost $3 \times 3$ factor falsifies Equation `eq:pentagon_korep`. -/
theorem erratum_eq_pentagon_korep_typo_2345 :
    let z : Fin 5 → ℝ := ![5, 4, 3, 2, 1]
    let c1234 := cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3)))
    let s1234 := cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3)))
    let c2345 := cSqrtRat (((z 1 - z 4) * (z 2 - z 3)) / ((z 1 - z 3) * (z 2 - z 4)))
    let s2345 := cSqrtRat (((z 1 - z 2) * (z 3 - z 4)) / ((z 1 - z 3) * (z 2 - z 4)))
    appAMatrix2 z * Matrix.of ![![c1234, -s1234, 0], ![s1234, c1234, 0], ![0, 0, 1]] ≠
      appAMatrix5 z * appAMatrix4 z *
        Matrix.of ![![c2345, 0, s2345], ![0, 1, 0], ![-s2345, 0, c2345]] := by
  dsimp only
  let z : Fin 5 → ℝ := ![5, 4, 3, 2, 1]
  have hz : z 4 < z 3 ∧ z 3 < z 2 ∧ z 2 < z 1 ∧ z 1 < z 0 := by simp [z]; norm_num
  have hinj : Function.Injective z := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [z] at h <;> rfl
  intro hbad
  have hgood := korepanov_pentagon_3x3_repaired hz
  dsimp only at hgood
  have hrhs := hgood.symm.trans hbad
  obtain ⟨_, _, _, ho4, ho5⟩ := appAMatrices_orthog hinj
  have hcancel : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
      appAMatrix5 z * appAMatrix4 z * X = appAMatrix5 z * appAMatrix4 z * Y → X = Y := by
    intro X Y heq
    have h1 := congrArg (fun M ↦ (appAMatrix4 z)ᵀ * ((appAMatrix5 z)ᵀ * M)) heq
    simp only [Matrix.mul_assoc] at h1
    have h2 : (appAMatrix5 z)ᵀ * (appAMatrix5 z * (appAMatrix4 z * X)) = appAMatrix4 z * X := by
      rw [← Matrix.mul_assoc (appAMatrix5 z)ᵀ, ho5.1, Matrix.one_mul]
    have h3 : (appAMatrix5 z)ᵀ * (appAMatrix5 z * (appAMatrix4 z * Y)) = appAMatrix4 z * Y := by
      rw [← Matrix.mul_assoc (appAMatrix5 z)ᵀ, ho5.1, Matrix.one_mul]
    rw [h2, h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho4.1, Matrix.one_mul, Matrix.one_mul] at h1
    exact h1
  have hmat := hcancel _ _ hrhs
  have h00 := congrArg (fun x : ℂ ↦ x ^ 2) (congrFun (congrFun hmat 0) 0)
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero] at h00
  rw [cSqrtRat_sq, cSqrtRat_sq] at h00
  have hreal := Complex.ofReal_injective h00
  simp only [z, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hreal
  norm_num at hreal

private lemma triCanonCode_mk_lt {a₁ b₁ c₁ x₁ y₁ z₁ a₂ b₂ c₂ x₂ y₂ z₂ : Fin 5}
    (h1 : a₁ ≠ b₁) (h2 : b₁ ≠ c₁) (h3 : c₁ ≠ a₁)
    (hx1 : x₁ < y₁) (hy1 : y₁ < z₁)
    (hs1 : ({a₁, b₁, c₁} : Finset (Fin 5)) = {x₁, y₁, z₁})
    (h4 : a₂ ≠ b₂) (h5 : b₂ ≠ c₂) (h6 : c₂ ≠ a₂)
    (hx2 : x₂ < y₂) (hy2 : y₂ < z₂)
    (hs2 : ({a₂, b₂, c₂} : Finset (Fin 5)) = {x₂, y₂, z₂})
    (hlex : x₁ < x₂ ∨ (x₁ = x₂ ∧ (y₁ < y₂ ∨ (y₁ = y₂ ∧ z₁ < z₂)))) :
    triCanonCode (OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3) <
      triCanonCode (OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6) := by
  have hv1 : triSortedVerts (OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3) = (x₁, y₁, z₁) :=
    triSortedVerts_of_lt hx1 hy1 _ (by rw [triVerts_mk, hs1])
  have hv2 : triSortedVerts (OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6) = (x₂, y₂, z₂) :=
    triSortedVerts_of_lt hx2 hy2 _ (by rw [triVerts_mk, hs2])
  have hne : triSortedVerts (OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3) ≠
      triSortedVerts (OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6) := by
    rw [hv1, hv2]; rintro ⟨rfl, rfl, rfl⟩
    rcases hlex with h | ⟨-, h | ⟨-, h⟩⟩ <;> exact lt_irrefl _ h
  rw [triCanonCode_lt_iff_lex hne, hv1, hv2]
  exact hlex

/-- **Erratum / convention witness (`main-en.tex:362,465`, Equations `eq:h` and `eq:wh`)**: there
exist consecutive single flips $g_1 : H_0 \to H_1$ and $g_2 : H_1 \to H_2$ on $n = 2$ such that
the reversed matrix product $A_2 A_1 = f_{n+3}(g_1 g_2)$ differs from the unreversed product
$A_1 A_2$ ($A_2 A_1 \neq A_1 A_2$). -/
theorem erratum_word_product_order_noncomm :
    ∃ (H₀ H₁ H₂ : FlipTriangulation 2 (stdOuter 2))
      (h₁ : IsSingleFlip H₀ H₁) (h₂ : IsSingleFlip H₁ H₂),
      let ζ := stdRatParams 2
      rationalFlipMatrix ζ h₂ * rationalFlipMatrix ζ h₁ ≠
        rationalFlipMatrix ζ h₁ * rationalFlipMatrix ζ h₂ := by
  let H₀ := stdBaseFlipTriangulation 2
  have hq₁ : ValidGlobalFlip H₀ (1, 2, 4, 3) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨.inr (.inr 1), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨.inr (.inr 0), Finset.mem_univ _, rfl⟩
    · intro hm
      rcases Finset.mem_map.mp hm with ⟨idx, _, h_ed⟩
      dsimp only [Function.Embedding.coeFn_mk] at h_ed
      rcases idx with ⟨⟨⟩⟩ | ⟨k⟩ | ⟨⟨k⟩ | ⟨j⟩⟩
      · revert h_ed; decide
      · fin_cases k <;> revert h_ed <;> decide
      · fin_cases k <;> revert h_ed <;> decide
      · fin_cases j <;> revert h_ed <;> decide
  let H₁ := stepGlobalFlip H₀ (1, 2, 4, 3) hq₁
  have hq₂ : ValidGlobalFlip H₁ (0, 1, 3, 4) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · simp only [H₁, stepGlobalFlip_tri, flipStrictTriangulation_tris, Finset.mem_insert,
        Finset.mem_erase]
      refine Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff], ?_⟩)
      exact Finset.mem_map.mpr ⟨.inl (), Finset.mem_univ _, rfl⟩
    · simp only [H₁, stepGlobalFlip_tri, flipStrictTriangulation_tris, Finset.mem_insert,
        Finset.mem_erase]
      refine Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff], ?_⟩)
      exact Finset.mem_map.mpr ⟨.inr (.inl 0), Finset.mem_univ _, rfl⟩
    · simp only [H₁, stepGlobalFlip_tri, flipStrictTriangulation_edges, Finset.mem_insert,
        Finset.mem_erase, not_or]
      exact ⟨by decide, fun hm ↦ hm.1 rfl⟩
  let H₂ := stepGlobalFlip H₁ (0, 1, 3, 4) hq₂
  let h₁ := isSingleFlip_stepGlobalFlip H₀ (1, 2, 4, 3) hq₁
  let h₂ := isSingleFlip_stepGlobalFlip H₁ (0, 1, 3, 4) hq₂
  refine ⟨H₀, H₁, H₂, h₁, h₂, ?_⟩
  dsimp only
  let ζ := stdRatParams 2
  have hζ := stdRatParams_injective 2
  let f₀ : Fin 5 → ↥H₀.tri.tris := fun k ↦
    match k with
    | 0 => ⟨OrientedTriangle.mk 0 1 3 (by decide) (by decide) (by decide),
        Finset.mem_map.mpr ⟨.inl (), Finset.mem_univ _, rfl⟩⟩
    | 1 => ⟨OrientedTriangle.mk 0 4 2 (by decide) (by decide) (by decide),
        Finset.mem_map.mpr ⟨.inr (.inl 1), Finset.mem_univ _, rfl⟩⟩
    | 2 => ⟨OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide),
        Finset.mem_map.mpr ⟨.inr (.inl 0), Finset.mem_univ _, rfl⟩⟩
    | 3 => ⟨OrientedTriangle.mk 1 2 4 (by decide) (by decide) (by decide),
        Finset.mem_map.mpr ⟨.inr (.inr 1), Finset.mem_univ _, rfl⟩⟩
    | 4 => ⟨OrientedTriangle.mk 1 4 3 (by decide) (by decide) (by decide),
        Finset.mem_map.mpr ⟨.inr (.inr 0), Finset.mem_univ _, rfl⟩⟩
  have hf₀_eq : f₀ = ⇑(triBasisEquiv H₀) :=
    eq_triBasisEquiv_of_strictMono H₀ f₀ (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 1) (z₁ := 3) (x₂ := 0) (y₂ := 2) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 2) (z₁ := 4) (x₂ := 0) (y₂ := 3) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 3) (z₁ := 4) (x₂ := 1) (y₂ := 2) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 1) (y₁ := 2) (z₁ := 4) (x₂ := 1) (y₂ := 3) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide))
  have hmem1 : ∀ t : OrientedTriangle (Fin 5),
      t ∈ ({OrientedTriangle.mk 0 1 3 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 0 4 2 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 2 4 3 (by decide) (by decide) (by decide)} : Finset _) →
      t ∈ H₁.tri.tris := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [H₁, stepGlobalFlip_tri, flipStrictTriangulation_tris, Finset.mem_insert,
      Finset.mem_erase]
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff],
        Finset.mem_map.mpr ⟨.inl (), Finset.mem_univ _, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff],
        Finset.mem_map.mpr ⟨.inr (.inl 1), Finset.mem_univ _, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff],
        Finset.mem_map.mpr ⟨.inr (.inl 0), Finset.mem_univ _, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  let f₁ : Fin 5 → ↥H₁.tri.tris := fun k ↦
    match k with
    | 0 => ⟨OrientedTriangle.mk 0 1 3 (by decide) (by decide) (by decide), hmem1 _ (by simp)⟩
    | 1 => ⟨OrientedTriangle.mk 0 4 2 (by decide) (by decide) (by decide), hmem1 _ (by simp)⟩
    | 2 => ⟨OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide), hmem1 _ (by simp)⟩
    | 3 => ⟨OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide), hmem1 _ (by simp)⟩
    | 4 => ⟨OrientedTriangle.mk 2 4 3 (by decide) (by decide) (by decide), hmem1 _ (by simp)⟩
  have hf₁_eq : f₁ = ⇑(triBasisEquiv H₁) :=
    eq_triBasisEquiv_of_strictMono H₁ f₁ (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 1) (z₁ := 3) (x₂ := 0) (y₂ := 2) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 2) (z₁ := 4) (x₂ := 0) (y₂ := 3) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 3) (z₁ := 4) (x₂ := 1) (y₂ := 2) (z₂ := 3)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 1) (y₁ := 2) (z₁ := 3) (x₂ := 2) (y₂ := 3) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide))
  have hmem2 : ∀ t : OrientedTriangle (Fin 5),
      t ∈ ({OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 0 4 2 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 1 3 4 (by decide) (by decide) (by decide),
            OrientedTriangle.mk 2 4 3 (by decide) (by decide) (by decide)} : Finset _) →
      t ∈ H₂.tri.tris := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [H₂, stepGlobalFlip_tri, flipStrictTriangulation_tris, Finset.mem_insert,
      Finset.mem_erase]
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff], hmem1 _ (by simp)⟩)
    · exact Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff], hmem1 _ (by simp)⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by simp [orientedTriangle_mk_eq_mk_iff],
        by simp [orientedTriangle_mk_eq_mk_iff], hmem1 _ (by simp)⟩)
  let f₂ : Fin 5 → ↥H₂.tri.tris := fun k ↦
    match k with
    | 0 => ⟨OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide), hmem2 _ (by simp)⟩
    | 1 => ⟨OrientedTriangle.mk 0 4 2 (by decide) (by decide) (by decide), hmem2 _ (by simp)⟩
    | 2 => ⟨OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide), hmem2 _ (by simp)⟩
    | 3 => ⟨OrientedTriangle.mk 1 3 4 (by decide) (by decide) (by decide), hmem2 _ (by simp)⟩
    | 4 => ⟨OrientedTriangle.mk 2 4 3 (by decide) (by decide) (by decide), hmem2 _ (by simp)⟩
  have hf₂_eq : f₂ = ⇑(triBasisEquiv H₂) :=
    eq_triBasisEquiv_of_strictMono H₂ f₂ (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 1) (z₁ := 4) (x₂ := 0) (y₂ := 2) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 0) (y₁ := 2) (z₁ := 4) (x₂ := 1) (y₂ := 2) (z₂ := 3)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 1) (y₁ := 2) (z₁ := 3) (x₂ := 1) (y₂ := 3) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide)
      · exact triCanonCode_mk_lt (x₁ := 1) (y₁ := 3) (z₁ := 4) (x₂ := 2) (y₂ := 3) (z₂ := 4)
          _ _ _ (by decide) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide)
          (by decide))
  intro heq
  -- Compare entry `(3, 0)` of `A₂ * A₁` vs `A₁ * A₂`!
  have hent := congrFun (congrFun heq 3) 0
  have hA₁ : rationalFlipMatrix ζ h₁ =
      matOfAmbientOp H₀ H₁ (rationalQuadOp ζ 1 2 4 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) := by
    rw [rationalFlipMatrix_def,
      rationalSingleFlipOp_eq_quad ζ hζ h₁ (isFlipPair_stepGlobalFlip H₀ (1, 2, 4, 3) hq₁)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hA₂ : rationalFlipMatrix ζ h₂ =
      matOfAmbientOp H₁ H₂ (rationalQuadOp ζ 0 1 3 4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) := by
    rw [rationalFlipMatrix_def,
      rationalSingleFlipOp_eq_quad ζ hζ h₂ (isFlipPair_stepGlobalFlip H₁ (0, 1, 3, 4) hq₂)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [hA₁, hA₂, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_five] at hent
  dsimp only [matOfAmbientOp_def] at hent
  rw [← hf₀_eq, ← hf₁_eq, ← hf₂_eq] at hent
  dsimp only [f₀, f₁, f₂, Fin.isValue, rationalQuadOp_apply, triBasisInd_def] at hent
  simp only [orientedTriangle_mk_eq_mk_iff] at hent
  norm_num [ζ, stdRatParams_def] at hent

/-- **Erratum witness (`main-en.tex:411` vs `L435, L460`)**: for pairwise distinct complex
parameters $\zeta : \mathrm{Fin}\,4 \to \mathbb{C}$ (such as $\zeta = (0, 1, 2, i)$), the
cross-ratio $\frac{(\zeta_0 - \zeta_3)(\zeta_1 - \zeta_2)}{(\zeta_0 - \zeta_2)(\zeta_1 - \zeta_3)}$
need not be real (hence admits no positive real square root as required in `L435`), and
$\mathbb{C}$ admits no strict linear order compatible with ring operations as used in Remark
`rem:alg_2` (`L460`). -/
theorem erratum_complex_params_cross_ratio_not_real :
    let ζ : Fin 4 → ℂ := ![0, 1, 2, Complex.I]
    Function.Injective ζ ∧
      (((ζ 0 - ζ 3) * (ζ 1 - ζ 2)) / ((ζ 0 - ζ 2) * (ζ 1 - ζ 3))).im ≠ 0 ∧
      ¬ ∃ r : ℝ, (r : ℂ) ^ 2 = ((ζ 0 - ζ 3) * (ζ 1 - ζ 2)) / ((ζ 0 - ζ 2) * (ζ 1 - ζ 3)) := by
  dsimp only
  let ζ : Fin 4 → ℂ := ![0, 1, 2, Complex.I]
  have hinj : Function.Injective ζ := by
    intro a b hab
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    fin_cases a <;> fin_cases b <;> simp [ζ] at hre him <;> rfl
  have hcr : ((ζ 0 - ζ 3) * (ζ 1 - ζ 2)) / ((ζ 0 - ζ 2) * (ζ 1 - ζ 3)) =
      (1 : ℂ) / 4 - (Complex.I : ℂ) / 4 := by
    simp only [ζ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num
  refine ⟨hinj, ?_, ?_⟩
  · rw [hcr]; simp
  · rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    rw [hcr, ← Complex.ofReal_pow, Complex.ofReal_im] at him
    simp at him

/-- **Erratum witness (`main-en.tex:933`, Appendix B)**: in the printed decimal summary matrix for
$A_{b_{kl}}$ (`main-en.tex` L930--940), omitting the imaginary unit $i$ from the purely imaginary
entries of row 3 yields sum of squares $4 \neq 1$ (and $4.0000046229 \neq 1$ for the rounded
decimals), violating complex orthogonality $A A^{\mathsf{T}} = I_9$, whereas restoring $\pm i$ from
the individual factor matrices (`L861--901`) satisfies $\sum_j v_j^2 = 1$. -/
theorem erratum_appB_printed_row_not_unit_norm :
    let v_exact : Fin 9 → ℂ :=
      ![0, 0, 1, cSqrtRat (3 / 5), -cSqrtRat (9 / 10), 0, 0,
        -((3 : ℂ) / 4) * Complex.I, cSqrtRat (-15 / 16)]
    let v_omitted_i : Fin 9 → ℂ :=
      ![0, 0, 1, cSqrtRat (3 / 5), -cSqrtRat (9 / 10), 0, 0, -((3 : ℂ) / 4), cSqrtRat (15 / 16)]
    let v_printed_dec : Fin 9 → ℚ :=
      ![0, 0, 1, 0.7746, -0.94868, 0, 0, -0.75, 0.96825]
    (∑ k : Fin 9, v_exact k ^ 2 = 1) ∧
      (∑ k : Fin 9, v_omitted_i k ^ 2 = 4 ∧ (4 : ℂ) ≠ 1) ∧
      (∑ k : Fin 9, v_printed_dec k ^ 2 ≠ 1) := by
  dsimp only
  refine ⟨?_, ⟨?_, by norm_num⟩, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      neg_sq, mul_pow, Complex.I_sq, cSqrtRat_sq]
    push_cast; ring
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      neg_sq, cSqrtRat_sq]
    push_cast; ring
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

end Papers.arxiv_2606_20473

end
