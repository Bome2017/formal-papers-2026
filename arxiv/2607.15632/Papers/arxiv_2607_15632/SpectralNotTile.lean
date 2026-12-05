module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "Both directions of Fuglede's
   conjecture fail in dimension two", arXiv:2607.15632, https://arxiv.org/abs/2607.15632v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tao Zhang,
"Both directions of Fuglede's conjecture fail in dimension two",
arXiv:2607.15632 (v1), https://arxiv.org/abs/2607.15632v1.
Original paper copyright (c) 2026 Tao Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2607_15632/README.md.
-/

public import Papers.arxiv_2607_15632.Defs

/-!
# A Spectral Set in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ That Does Not Tile

Construction of an explicit $60$-element spectral subset $A_+ \subseteq \mathbb{Z}_{60} \times
\mathbb{Z}_{12}$ with explicit $60$-element spectrum $\Lambda_+ \subseteq \mathbb{Z}_{60} \times
\mathbb{Z}_{12}$ such that $A_+$ does not tile $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ by
translations:

1. **Three spectra of the seed graph (`specLayer0`, `specLayer1`, `specSubgroupH0`, `specLayer2`,
   `specLayerFamily`)**: the $12$-element vertical subgroup $V_0$, diagonal subgroup $V_1$, and
   coset union $V_2 = H_0 \cup ((1, 2) + H_0)$ in $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$, each
   forming a spectrum of the $12$-point seed graph $E$ (`seedGraph`), and symmetrically having $E$
   as a spectrum.
2. **Absence of a common tiling complement (`not_exists_common_complement_specLayer`)**: quotient
   projection $\phi : \mathbb{Z}_{12}^2 \to \mathbb{Z}_4 \times \mathbb{Z}_6$,
   $(x, y) \mapsto (x \bmod 4,\, x + y \bmod 6)$ with kernel $H_0$, inducing a direct factorization
   $P + \{(0, 0), (1, 3)\} = \mathbb{Z}_4 \times \mathbb{Z}_6$ whose fiber parity invariant
   contradicts the permutation parity forced by $V_1 + C = \mathbb{Z}_{12}^2$.
3. **Five-layer amplification (`specLayerAssign`, `layeredSpectralPlus`, `layeredSpectrumGamma`)**:
   the $60$-element layered subset $\widetilde{A}_+ \subseteq \mathbb{Z}_{12}^2 \times \mathbb{Z}_5$
   having spectrum $\Gamma = E \times \mathbb{Z}_5$ while failing to tile
   $\mathbb{Z}_{12}^2 \times \mathbb{Z}_5$ via $V_0 - V_1 = \mathbb{Z}_{12}^2$.
4. **Chinese-remainder counterexample (`spectralPlus`, `spectrumPlus`)**: transfer along the
   adjoint Chinese remainder isomorphisms $\Phi, \Psi$ to $A_+, \Lambda_+ \subseteq
   \mathbb{Z}_{60} \times \mathbb{Z}_{12}$.

## Main declarations

In namespace `Papers.arxiv_2607_15632`:

- `specLayer0`, `specLayer1`, `specSubgroupH0`, `specLayer2`, `specLayerFamily`,
  `ncard_specLayer0`, `ncard_specLayer1`, `ncard_specLayer2`, `ncard_specLayerFamily`
- `isSpectrum2D_seedGraph_specLayer0`, `isSpectrum2D_seedGraph_specLayer1`,
  `isSpectrum2D_seedGraph_specLayer2`, `isSpectrum2D_seedGraph_specLayerFamily`,
  `isSpectrum2D_specLayerFamily_seedGraph`
- `not_exists_common_complement_specLayer`
- `specLayerAssign`, `layeredSpectralPlus`, `layeredSpectralPlus_eq_union`,
  `layeredSpectrumGamma`, `specLayer0_sub_specLayer1`,
  `nonzero_slabs_subset_sub_layeredSpectralPlus`, `isDualSpectrum_layeredSpectralPlus_gamma`,
  `not_isGroupTile_layeredSpectralPlus`,
  `isDualSpectrum_and_not_isGroupTile_layeredSpectralPlus`
- `spectralPlus`, `spectrumPlus`, `spectralPlus_eq_explicit`, `spectrumPlus_eq_explicit`,
  `ncard_spectralPlus`, `ncard_spectrumPlus`, `nonempty_spectralPlus`,
  `isSpectrum2D_spectralPlus_spectrumPlus`, `isSpectralFinite_spectralPlus`,
  `not_isGroupTile_spectralPlus`, `spectralPlus_ncard_and_isSpectrum2D_and_not_isGroupTile`

## Source correspondence

`Fuglede-dim2-0715.tex` (`arXiv:2607.15632v1`, §4
`\label{sec:spectral-not-tile}`, lines 641–849):
- Lines 655–662: `specLayer0`, `specLayer1`, `specSubgroupH0`, `specLayer2`, `specLayerFamily`,
  `ncard_specLayer0`, `ncard_specLayer1`, `ncard_specLayer2`.
- `\label{lem:three-spectra}` and `\eqref{eq:r-s-table}` (lines 664–707):
  `isSpectrum2D_seedGraph_specLayer0`, `isSpectrum2D_seedGraph_specLayer1`,
  `isSpectrum2D_seedGraph_specLayer2`, `isSpectrum2D_seedGraph_specLayerFamily`,
  `isSpectrum2D_specLayerFamily_seedGraph`.
- `\label{prop:no-common-complement}` and `\eqref{eq:P-two-tile}` (lines 709–768):
  `not_exists_common_complement_specLayer`.
- `\label{prop:Atilde-plus}`, `\eqref{eq:V0-minus-V1}`, and `\eqref{eq:full-nonzero-slabs}`
  (lines 772–818): `specLayerAssign`, `layeredSpectralPlus`, `layeredSpectralPlus_eq_union`,
  `layeredSpectrumGamma`, `specLayer0_sub_specLayer1`,
  `nonzero_slabs_subset_sub_layeredSpectralPlus`, `isDualSpectrum_layeredSpectralPlus_gamma`,
  `not_isGroupTile_layeredSpectralPlus`, `isDualSpectrum_and_not_isGroupTile_layeredSpectralPlus`.
- `\label{thm:main-spectral}` and `\eqref{eq:Lambda-plus-explicit}` (lines 645–651, 820–849):
  `spectralPlus`, `spectrumPlus`, `spectralPlus_eq_explicit`, `spectrumPlus_eq_explicit`,
  `ncard_spectralPlus`, `ncard_spectrumPlus`, `isSpectrum2D_spectralPlus_spectrumPlus`,
  `isSpectralFinite_spectralPlus`, `not_isGroupTile_spectralPlus`,
  `spectralPlus_ncard_and_isSpectrum2D_and_not_isGroupTile`.

## Formalization Notes

None.
-/

public section

open Function Set
open scoped BigOperators ComplexConjugate Pointwise

namespace Papers.arxiv_2607_15632

/-! ### 1. Three spectra $V_0, V_1, V_2 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ -/

/-- The $12$-element vertical subgroup $V_0 = \{(0, k) : k \in \mathbb{Z}_{12}\} \subseteq
\mathbb{Z}_{12}^2$. -/
def specLayer0 : Set (ZMod 12 × ZMod 12) := Set.range fun k : ZMod 12 ↦ ((0 : ZMod 12), k)
lemma specLayer0_def : specLayer0 = Set.range fun k : ZMod 12 ↦ ((0 : ZMod 12), k) := by rfl
@[simp, grind =] lemma mem_specLayer0_iff {p : ZMod 12 × ZMod 12} :
    p ∈ specLayer0 ↔ p.1 = 0 := by rcases p with ⟨x, y⟩; simp [specLayer0, eq_comm]

/-- The vertical set $V_0 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ has cardinality $12$. -/
@[simp] theorem ncard_specLayer0 : specLayer0.ncard = 12 := by
  rw [specLayer0_def, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card 12]

/-- The $12$-element diagonal subgroup $V_1 = \{(k, k) : k \in \mathbb{Z}_{12}\} \subseteq
\mathbb{Z}_{12}^2$. -/
def specLayer1 : Set (ZMod 12 × ZMod 12) := Set.range fun k : ZMod 12 ↦ (k, k)
lemma specLayer1_def : specLayer1 = Set.range fun k : ZMod 12 ↦ (k, k) := by rfl
@[simp, grind =] lemma mem_specLayer1_iff {p : ZMod 12 × ZMod 12} :
    p ∈ specLayer1 ↔ p.1 = p.2 := by
  rcases p with ⟨x, y⟩; simp only [specLayer1, Set.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨k, hk1, hk2⟩ ↦ hk1.symm.trans hk2, fun h ↦ ⟨x, rfl, h⟩⟩

/-- The diagonal set $V_1 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ has cardinality $12$. -/
@[simp] theorem ncard_specLayer1 : specLayer1.ncard = 12 := by
  rw [specLayer1_def, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card 12]

/-- The order-$6$ cyclic subgroup $H_0 = \langle (4, 2) \rangle \le \mathbb{Z}_{12}^2$. -/
def specSubgroupH0 : AddSubgroup (ZMod 12 × ZMod 12) :=
  AddSubgroup.zmultiples ((4 : ZMod 12), (2 : ZMod 12))
lemma specSubgroupH0_def :
    specSubgroupH0 = AddSubgroup.zmultiples ((4 : ZMod 12), (2 : ZMod 12)) := by rfl
@[grind =] lemma mem_specSubgroupH0_iff {p : ZMod 12 × ZMod 12} :
    p ∈ specSubgroupH0 ↔ ∃ n : ℤ, n • ((4 : ZMod 12), (2 : ZMod 12)) = p :=
  AddSubgroup.mem_zmultiples_iff

/-- The $12$-element coset union $V_2 = H_0 \cup ((1, 2) + H_0) \subseteq \mathbb{Z}_{12}^2$. -/
def specLayer2 : Set (ZMod 12 × ZMod 12) :=
  (specSubgroupH0 : Set (ZMod 12 × ZMod 12)) ∪
    (((1 : ZMod 12), (2 : ZMod 12)) +ᵥ (specSubgroupH0 : Set (ZMod 12 × ZMod 12)))
lemma specLayer2_def :
    specLayer2 = (specSubgroupH0 : Set (ZMod 12 × ZMod 12)) ∪
      (((1 : ZMod 12), (2 : ZMod 12)) +ᵥ (specSubgroupH0 : Set (ZMod 12 × ZMod 12))) := by rfl
@[simp, grind =] lemma mem_specLayer2_iff {p : ZMod 12 × ZMod 12} :
    p ∈ specLayer2 ↔
      p ∈ specSubgroupH0 ∨ p - ((1 : ZMod 12), (2 : ZMod 12)) ∈ specSubgroupH0 := by
  rw [specLayer2_def, Set.mem_union, SetLike.mem_coe]
  refine or_congr_right ⟨fun ⟨h, hh, heq⟩ ↦ ?_, fun hmem ↦ ⟨_, hmem, add_sub_cancel _ _⟩⟩
  rw [← heq]; change ((1 : ZMod 12), (2 : ZMod 12)) + h - _ ∈ specSubgroupH0
  rwa [add_sub_cancel_left]

private def specLayer2Param (q : ZMod 6 × ZMod 2) : ZMod 12 × ZMod 12 :=
  q.1.val • ((4 : ZMod 12), (2 : ZMod 12)) + q.2.val • ((1 : ZMod 12), (2 : ZMod 12))

private lemma injective_specLayer2Param : Function.Injective specLayer2Param := by decide

private lemma zmod2_eq_zero_or_one (δ : ZMod 2) : δ = 0 ∨ δ = 1 := by revert δ; decide

private lemma coe_specSubgroupH0_eq_range :
    (specSubgroupH0 : Set (ZMod 12 × ZMod 12)) =
      Set.range fun k : ZMod 6 ↦ k.val • ((4 : ZMod 12), (2 : ZMod 12)) := by
  ext p; rw [SetLike.mem_coe, mem_specSubgroupH0_iff, Set.mem_range]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k.val, (natCast_zsmul _ _).trans hk⟩⟩
  subst hn
  have hmod : 0 ≤ n % 6 := Int.emod_nonneg n (by norm_num)
  have hlt : (n % 6).toNat < 6 := by
    have hlt' := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 6); omega
  have h6 : (6 : ℤ) • ((4 : ZMod 12), (2 : ZMod 12)) = 0 := by decide
  refine ⟨⟨(n % 6).toNat, hlt⟩, ?_⟩
  calc (⟨(n % 6).toNat, hlt⟩ : ZMod 6).val • ((4 : ZMod 12), (2 : ZMod 12))
      = (n % 6) • ((4 : ZMod 12), (2 : ZMod 12)) := by
          rw [← natCast_zsmul, Int.toNat_of_nonneg hmod]
    _ = (6 * (n / 6) + n % 6) • ((4 : ZMod 12), (2 : ZMod 12)) := by
          rw [add_zsmul, mul_comm, mul_zsmul, h6, smul_zero, zero_add]
    _ = n • ((4 : ZMod 12), (2 : ZMod 12)) := by rw [(by omega : 6 * (n / 6) + n % 6 = n)]

private lemma specLayer2_eq_range_param : specLayer2 = Set.range specLayer2Param := by
  ext p
  rw [mem_specLayer2_iff, ← SetLike.mem_coe, ← SetLike.mem_coe,
    coe_specSubgroupH0_eq_range, Set.mem_range, Set.mem_range, Set.mem_range]
  have hp0 : ∀ k : ZMod 6, specLayer2Param (k, 0) = k.val • ((4 : ZMod 12), (2 : ZMod 12)) :=
    fun k ↦ by change _ + (0 : ℕ) • _ = _; rw [zero_smul, add_zero]
  have hp1 : ∀ k : ZMod 6, specLayer2Param (k, 1) =
      k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12)) :=
    fun k ↦ by change _ + (1 : ℕ) • _ = _; rw [one_smul]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, hk⟩)
    · exact ⟨(k, 0), hp0 k⟩
    · exact ⟨(k, 1), by rw [hp1 k, hk, sub_add_cancel]⟩
  · rintro ⟨⟨k, δ⟩, rfl⟩
    rcases zmod2_eq_zero_or_one δ with rfl | rfl
    · exact Or.inl ⟨k, (hp0 k).symm⟩
    · exact Or.inr ⟨k, by rw [hp1 k, add_sub_cancel_right]⟩

/-- The coset union $V_2 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ has cardinality $12$. -/
@[simp] theorem ncard_specLayer2 : specLayer2.ncard = 12 := by
  rw [specLayer2_eq_range_param, ← Set.image_univ,
    Set.ncard_image_of_injective _ injective_specLayer2Param,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card 6, ZMod.card 2]

/-- The indexed family $(V_0, V_1, V_2)$ of three $12$-element spectra of `seedGraph`. -/
def specLayerFamily : Fin 3 → Set (ZMod 12 × ZMod 12) := ![specLayer0, specLayer1, specLayer2]
lemma specLayerFamily_def : specLayerFamily = ![specLayer0, specLayer1, specLayer2] := by rfl
@[simp] lemma specLayerFamily_zero : specLayerFamily 0 = specLayer0 := by rfl
@[simp] lemma specLayerFamily_one : specLayerFamily 1 = specLayer1 := by rfl
@[simp] lemma specLayerFamily_two : specLayerFamily 2 = specLayer2 := by rfl

/-- Each set $V_i$ in `specLayerFamily` has cardinality $12$. -/
@[simp] theorem ncard_specLayerFamily (i : Fin 3) : (specLayerFamily i).ncard = 12 := by
  fin_cases i <;> simp

/-! ### 2. Spectrality of $V_0$, $V_1$, and $V_2$ for the seed graph $E$ -/

private lemma seedGraph_eq_coe_image :
    seedGraph = ((Finset.univ.image fun y : ZMod 12 ↦ (seedProfile y, y)) :
      Set (ZMod 12 × ZMod 12)) := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, seedGraph_eq_range]
private lemma fourierInd_seedGraph (ξ : ZMod 12 × ZMod 12) :
    fourierInd seedGraph ξ = ∑ y : ZMod 12, ZMod.stdAddChar (ξ.1 * seedProfile y + ξ.2 * y) := by
  rw [seedGraph_eq_coe_image, fourierInd_coe_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  exact Finset.sum_congr rfl fun y _ ↦ (AddChar.map_add_eq_mul _ _ _).symm
private lemma sum_stdAddChar_mul_eq_zero {n : ℕ} [NeZero n] {c : ZMod n} (hc : c ≠ 0) :
    (∑ x : ZMod n, ZMod.stdAddChar (c * x)) = 0 := by
  have hχ : zmodAddCharEquiv n c ≠ 0 :=
    (map_ne_zero_iff (zmodAddCharEquiv n) (zmodAddCharEquiv n).injective).mpr hc
  simpa only [zmodAddCharEquiv_apply, hχ, ↓reduceIte] using
    AddChar.sum_eq_ite (zmodAddCharEquiv n c)

/-- The vertical subgroup $V_0$ is a spectrum of the seed graph $E$. -/
theorem isSpectrum2D_seedGraph_specLayer0 : IsSpectrum2D seedGraph specLayer0 := by
  rw [isSpectrum2D_iff_ncard_and_fourierInd, ncard_specLayer0, ncard_seedGraph]
  refine ⟨rfl, fun ⟨x₁, k₁⟩ h₁ ⟨x₂, k₂⟩ h₂ hne ↦ ?_⟩
  obtain rfl : x₁ = 0 := mem_specLayer0_iff.mp h₁
  obtain rfl : x₂ = 0 := mem_specLayer0_iff.mp h₂
  rw [fourierInd_seedGraph]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, zero_mul, zero_add]
  exact sum_stdAddChar_mul_eq_zero (sub_ne_zero.mpr fun h ↦ hne (Prod.ext rfl h.symm))

/-- The diagonal subgroup $V_1$ is a spectrum of the seed graph $E$. -/
theorem isSpectrum2D_seedGraph_specLayer1 : IsSpectrum2D seedGraph specLayer1 := by
  rw [isSpectrum2D_iff_ncard_and_fourierInd, ncard_specLayer1, ncard_seedGraph]
  refine ⟨rfl, fun ⟨k₁, y₁⟩ h₁ ⟨k₂, y₂⟩ h₂ hne ↦ ?_⟩
  obtain rfl : k₁ = y₁ := mem_specLayer1_iff.mp h₁
  obtain rfl : k₂ = y₂ := mem_specLayer1_iff.mp h₂
  have hk : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Prod.ext h.symm h.symm)
  rw [fourierInd_seedGraph]
  simp only [Prod.fst_sub, Prod.snd_sub, ← mul_add]
  let e := Equiv.ofBijective _ bijective_seedProfile_add_id
  change (∑ y : ZMod 12, ZMod.stdAddChar ((k₂ - k₁) * e y)) = 0
  rw [e.sum_comp (fun z : ZMod 12 ↦ ZMod.stdAddChar ((k₂ - k₁) * z))]
  exact sum_stdAddChar_mul_eq_zero hk

private def seedFiberMap (p : ZMod 6 × ZMod 2) : ZMod 12 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0 | 0, _ => 10 | 1, 0 => 9 | 1, _ => 11 | 2, 0 => 2 | 2, _ => 6
  | 3, 0 => 5 | 3, _ => 7 | 4, 0 => 4 | 4, _ => 8 | _, 0 => 3 | _, _ => 1
private def seedFiberSRep (r : ZMod 6) : ZMod 12 :=
  match r.val with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 5 | _ => 1
private lemma bijective_seedFiberMap : Function.Bijective seedFiberMap := by decide
private lemma seedFiberMap_r_eq (p : ZMod 6 × ZMod 2) :
    4 * seedProfile (seedFiberMap p) + 2 * seedFiberMap p = 2 * (p.1.val : ZMod 12) := by
  revert p; decide
private lemma seedFiberMap_s_eq (p : ZMod 6 × ZMod 2) :
    seedProfile (seedFiberMap p) + 2 * seedFiberMap p =
      seedFiberSRep p.1 + 6 * (p.2.val : ZMod 12) := by revert p; decide
private lemma stdAddChar_mul_two_zmod12 (m : ℤ) :
    ZMod.stdAddChar ((2 * m : ℤ) : ZMod 12) = ZMod.stdAddChar (m : ZMod 6) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
private lemma one_add_stdAddChar_six_zmod12 : 1 + ZMod.stdAddChar (6 : ZMod 12) = 0 := by
  set z : ℂ := ZMod.stdAddChar (6 : ZMod 12)
  have hz_sq : z * z = 1 := by
    dsimp only [z]
    rw [← AddChar.map_add_eq_mul, show (6 : ZMod 12) + 6 = 0 by decide, AddChar.map_zero_eq_one]
  have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    absurd (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)) (by decide)
  exact (mul_eq_zero.mp (by linear_combination hz_sq : (z - 1) * (1 + z) = 0)).resolve_left hz_ne
private lemma specLayer2Param_sub_same_snd (k₁ k₂ : ZMod 6) (δ : ZMod 2) :
    specLayer2Param (k₂, δ) - specLayer2Param (k₁, δ) =
      (k₂ - k₁).val • ((4 : ZMod 12), (2 : ZMod 12)) := by revert k₁ k₂ δ; decide
private lemma specLayer2Param_sub_zero_one (k₁ k₂ : ZMod 6) :
    specLayer2Param (k₂, 1) - specLayer2Param (k₁, 0) =
      (k₂ - k₁).val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12)) := by
  revert k₁ k₂; decide

private lemma fourierInd_seedGraph_h0 {k : ZMod 6} (hk : k ≠ 0) :
    fourierInd seedGraph (k.val • ((4 : ZMod 12), (2 : ZMod 12))) = 0 := by
  rw [fourierInd_seedGraph]
  let e := Equiv.ofBijective seedFiberMap bijective_seedFiberMap
  rw [← e.sum_comp]; simp only [e, Equiv.ofBijective_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  have hterm : ∀ r : ZMod 6,
      ZMod.stdAddChar ((k.val • ((4 : ZMod 12), (2 : ZMod 12))).1 *
          seedProfile (seedFiberMap (r, ε)) +
        (k.val • ((4 : ZMod 12), (2 : ZMod 12))).2 * seedFiberMap (r, ε)) =
      ZMod.stdAddChar (k * r) := fun r ↦ by
    have hfst : (k.val • ((4 : ZMod 12), (2 : ZMod 12))).1 = (k.val : ZMod 12) * 4 :=
      nsmul_eq_mul k.val 4
    have hsnd : (k.val • ((4 : ZMod 12), (2 : ZMod 12))).2 = (k.val : ZMod 12) * 2 :=
      nsmul_eq_mul k.val 2
    have hlin : (k.val • ((4 : ZMod 12), (2 : ZMod 12))).1 * seedProfile (seedFiberMap (r, ε)) +
        (k.val • ((4 : ZMod 12), (2 : ZMod 12))).2 * seedFiberMap (r, ε) =
        ((2 * ((k.val * r.val : ℕ) : ℤ) : ℤ) : ZMod 12) := by
      rw [hfst, hsnd]
      calc (k.val : ZMod 12) * 4 * seedProfile (seedFiberMap (r, ε)) +
            (k.val : ZMod 12) * 2 * seedFiberMap (r, ε)
          = (k.val : ZMod 12) * (2 * (r.val : ZMod 12)) := by
              rw [← seedFiberMap_r_eq (r, ε)]; ring
        _ = ((2 * ((k.val * r.val : ℕ) : ℤ) : ℤ) : ZMod 12) := by push_cast; ring
    have hkr : (((k.val * r.val : ℕ) : ℤ) : ZMod 6) = k * r := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hlin, stdAddChar_mul_two_zmod12, hkr]
  simp_rw [hterm]; exact sum_stdAddChar_mul_eq_zero hk

private lemma fourierInd_seedGraph_coset (k : ZMod 6) :
    fourierInd seedGraph
      (k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))) = 0 := by
  rw [fourierInd_seedGraph]
  let e := Equiv.ofBijective seedFiberMap bijective_seedFiberMap
  rw [← e.sum_comp]; simp only [e, Equiv.ofBijective_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hfst : (k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))).1 =
      (k.val : ZMod 12) * 4 + 1 := congrArg (· + 1) (nsmul_eq_mul k.val 4)
  have hsnd : (k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))).2 =
      (k.val : ZMod 12) * 2 + 2 := congrArg (· + 2) (nsmul_eq_mul k.val 2)
  have hterm : ∀ ε : ZMod 2,
      ZMod.stdAddChar
        ((k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))).1 *
            seedProfile (seedFiberMap (r, ε)) +
          (k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))).2 *
            seedFiberMap (r, ε)) =
      ZMod.stdAddChar (2 * (k.val : ZMod 12) * (r.val : ZMod 12) + seedFiberSRep r) *
        ZMod.stdAddChar (6 * (ε.val : ZMod 12)) := fun ε ↦ by
    have hlin :
        (k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))).1 *
            seedProfile (seedFiberMap (r, ε)) +
          (k.val • ((4 : ZMod 12), (2 : ZMod 12)) + ((1 : ZMod 12), (2 : ZMod 12))).2 *
            seedFiberMap (r, ε) =
        (2 * (k.val : ZMod 12) * (r.val : ZMod 12) + seedFiberSRep r) +
          6 * (ε.val : ZMod 12) := by
      rw [hfst, hsnd]
      calc ((k.val : ZMod 12) * 4 + 1) * seedProfile (seedFiberMap (r, ε)) +
            ((k.val : ZMod 12) * 2 + 2) * seedFiberMap (r, ε)
          = (k.val : ZMod 12) * (2 * (r.val : ZMod 12)) +
              (seedFiberSRep r + 6 * (ε.val : ZMod 12)) := by
              rw [← seedFiberMap_r_eq (r, ε), ← seedFiberMap_s_eq (r, ε)]; ring
        _ = (2 * (k.val : ZMod 12) * (r.val : ZMod 12) + seedFiberSRep r) +
              6 * (ε.val : ZMod 12) := by ring
    rw [hlin, AddChar.map_add_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
    show (6 * ((0 : ZMod 2).val : ZMod 12) : ZMod 12) = 0 by decide,
    show (6 * ((1 : ZMod 2).val : ZMod 12) : ZMod 12) = 6 by decide,
    AddChar.map_zero_eq_one, one_add_stdAddChar_six_zmod12, mul_zero]

/-- The coset union $V_2 = H_0 \cup ((1, 2) + H_0)$ is a spectrum of the seed graph $E$. -/
theorem isSpectrum2D_seedGraph_specLayer2 : IsSpectrum2D seedGraph specLayer2 := by
  rw [isSpectrum2D_iff_ncard_and_fourierInd, ncard_specLayer2, ncard_seedGraph]
  refine ⟨rfl, fun ξ₁ h₁ ξ₂ h₂ hne ↦ ?_⟩
  rw [specLayer2_eq_range_param] at h₁ h₂
  obtain ⟨⟨k₁, δ₁⟩, rfl⟩ := h₁; obtain ⟨⟨k₂, δ₂⟩, rfl⟩ := h₂
  by_cases hδ : δ₁ = δ₂
  · subst hδ
    rw [specLayer2Param_sub_same_snd]
    exact fourierInd_seedGraph_h0
      (sub_ne_zero.mpr fun h ↦ hne (congrArg (fun k ↦ specLayer2Param (k, δ₁)) h.symm))
  · rcases zmod2_eq_zero_or_one δ₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one δ₂ with rfl | rfl
    · exact absurd rfl hδ
    · rw [specLayer2Param_sub_zero_one]; exact fourierInd_seedGraph_coset (k₂ - k₁)
    · rw [show specLayer2Param (k₂, 0) - specLayer2Param (k₁, 1) =
        -(specLayer2Param (k₁, 1) - specLayer2Param (k₂, 0)) by abel,
        fourierInd_neg, specLayer2Param_sub_zero_one, fourierInd_seedGraph_coset, star_zero]
    · exact absurd rfl hδ

/-- Each of $V_0$, $V_1$, and $V_2$ in `specLayerFamily` is a spectrum of the seed graph $E$. -/
theorem isSpectrum2D_seedGraph_specLayerFamily (i : Fin 3) :
    IsSpectrum2D seedGraph (specLayerFamily i) := by
  fin_cases i
  · exact isSpectrum2D_seedGraph_specLayer0
  · exact isSpectrum2D_seedGraph_specLayer1
  · exact isSpectrum2D_seedGraph_specLayer2

/-- The seed graph $E$ is a spectrum of each of $V_0$, $V_1$, and $V_2$ in `specLayerFamily`. -/
theorem isSpectrum2D_specLayerFamily_seedGraph (i : Fin 3) :
    IsSpectrum2D (specLayerFamily i) seedGraph :=
  isSpectrum2D_comm.mp (isSpectrum2D_seedGraph_specLayerFamily i)

/-! ### 3. Absence of a common tiling complement for $V_0$, $V_1$, and $V_2$ -/

private abbrev quotCast4 : ZMod 12 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)
private abbrev quotCast6 : ZMod 12 →+* ZMod 6 := ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6)

private def quotHomPhi : ZMod 12 × ZMod 12 →+ ZMod 4 × ZMod 6 where
  toFun p := (quotCast4 p.1, quotCast6 (p.1 + p.2))
  map_zero' := by simp
  map_add' p q := by ext <;> simp [add_add_add_comm]

private lemma quotHomPhi_zero_witness (x y : ZMod 12) :
    quotCast4 x = 0 → quotCast6 (x + y) = 0 →
      (((y.val / 2 : ℕ) : ZMod 12) * 4, ((y.val / 2 : ℕ) : ZMod 12) * 2) = (x, y) := by
  revert x y; decide

private lemma quotHomPhi_eq_zero_iff {p : ZMod 12 × ZMod 12} :
    quotHomPhi p = 0 ↔ p ∈ specSubgroupH0 := by
  rcases p with ⟨x, y⟩; constructor
  · intro hp; rw [mem_specSubgroupH0_iff]; refine ⟨((y.val / 2 : ℕ) : ℤ), ?_⟩
    rw [natCast_zsmul]; change ((y.val / 2) • (4 : ZMod 12), (y.val / 2) • (2 : ZMod 12)) = (x, y)
    rw [nsmul_eq_mul, nsmul_eq_mul]
    exact quotHomPhi_zero_witness x y (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  · rw [← SetLike.mem_coe, coe_specSubgroupH0_eq_range]
    rintro ⟨k, hk⟩; rw [← hk]; clear x y hk; revert k; decide

private lemma surjective_quotHomPhi : Function.Surjective quotHomPhi := fun ⟨a, b⟩ ↦
  ⟨((a.val : ZMod 12), (b.val : ZMod 12) - (a.val : ZMod 12)), by
    change (quotCast4 (a.val : ZMod 12),
      quotCast6 ((a.val : ZMod 12) + ((b.val : ZMod 12) - (a.val : ZMod 12)))) = (a, b)
    rw [add_sub_cancel, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]⟩

private lemma quotHomPhi_specLayer2Param_cases (q : ZMod 6 × ZMod 2) :
    quotHomPhi (specLayer2Param q) = (0, 0) ∨
      quotHomPhi (specLayer2Param q) = ((1 : ZMod 4), (3 : ZMod 6)) := by revert q; decide

private lemma image_quotHomPhi_specLayer2 :
    quotHomPhi '' specLayer2 = {(0, 0), ((1 : ZMod 4), (3 : ZMod 6))} := by
  rw [specLayer2_eq_range_param]; ext w
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ quotHomPhi_specLayer2Param_cases q,
    fun h ↦ h.elim (fun hw ↦ hw ▸ ⟨(0, 0), by decide⟩) (fun hw ↦ hw ▸ ⟨(0, 1), by decide⟩)⟩

private lemma card_filter_quotCast4 (r : ZMod 4) :
    (Finset.univ.filter fun x : ZMod 12 ↦ quotCast4 x = r).card = 3 := by revert r; decide
private lemma quotCast6_add_even_iff_sub_even (a b : ZMod 12) :
    (quotCast6 (a + b)).val % 2 = 0 ↔ (a - b).val % 2 = 0 := by revert a b; decide
private lemma zmod6_sub_three_even_iff (s : ZMod 6) :
    (s - 3).val % 2 = 0 ↔ ¬ s.val % 2 = 0 := by revert s; decide
private lemma zmod6_sub_three_sub_three (s : ZMod 6) : (s - 3) - 3 = s := by revert s; decide

/-- There is no subset $C \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ that simultaneously
forms a direct sum with $V_0$, $V_1$, and $V_2$. -/
theorem not_exists_common_complement_specLayer :
    ¬ ∃ C : Set (ZMod 12 × ZMod 12),
        IsDirectSum specLayer0 C ∧ IsDirectSum specLayer1 C ∧ IsDirectSum specLayer2 C := by
  classical
  rintro ⟨C, h0, h1, h2⟩
  have hex_y : ∀ x : ZMod 12, ∃ y : ZMod 12, (x, y) ∈ C := fun x ↦ by
    obtain ⟨⟨vx, vy⟩, hv, ⟨cx, cy⟩, hc, hsum⟩ := h0.exists (x, 0)
    obtain rfl : vx = 0 := mem_specLayer0_iff.mp hv
    have hcx : cx = x := by simpa using congrArg Prod.fst hsum
    exact ⟨cy, hcx ▸ hc⟩
  have huniq_y : ∀ x y₁ y₂ : ZMod 12, (x, y₁) ∈ C → (x, y₂) ∈ C → y₁ = y₂ :=
    fun x y₁ y₂ hy₁ hy₂ ↦ congrArg Prod.snd <|
      (h0.eq_of_add_eq (mem_specLayer0_iff.mpr rfl) (mem_specLayer0_iff.mpr rfl) hy₁ hy₂
        (by ext <;> simp : ((0 : ZMod 12), y₂ - y₁) + (x, y₁) = ((0 : ZMod 12), 0) + (x, y₂))).2
  let g : ZMod 12 → ZMod 12 := fun x ↦ Classical.choose (hex_y x)
  have hg_mem : ∀ x : ZMod 12, (x, g x) ∈ C := fun x ↦ Classical.choose_spec (hex_y x)
  have hC_iff : ∀ x y : ZMod 12, (x, y) ∈ C ↔ y = g x := fun x y ↦
    ⟨fun hy ↦ huniq_y x y (g x) hy (hg_mem x), fun h ↦ h ▸ hg_mem x⟩
  have hinj_h : Function.Injective (fun x : ZMod 12 ↦ x - g x) := fun x₁ x₂ hdiff ↦ by
    have heq : (x₂ - x₁, x₂ - x₁) + (x₁, g x₁) = ((0 : ZMod 12), 0) + (x₂, g x₂) := by
      refine Prod.ext (by simp only [Prod.fst_add]; abel) ?_
      change (x₂ - x₁) + g x₁ = 0 + g x₂
      exact sub_eq_zero.mp (by
        calc (x₂ - x₁) + g x₁ - (0 + g x₂) = (x₂ - g x₂) - (x₁ - g x₁) := by abel
          _ = 0 := sub_eq_zero.mpr hdiff.symm)
    exact congrArg Prod.fst <| (h1.eq_of_add_eq (mem_specLayer1_iff.mpr rfl)
      (mem_specLayer1_iff.mpr rfl) (hg_mem x₁) (hg_mem x₂) heq).2
  have hbij_h : Function.Bijective (fun x : ZMod 12 ↦ x - g x) :=
    Finite.injective_iff_bijective.mp hinj_h
  let ψ : ZMod 12 → ZMod 4 × ZMod 6 := fun x ↦ quotHomPhi (x, g x)
  have hinj_ψ : Function.Injective ψ := fun x₁ x₂ hψ ↦ by
    have hker : (x₁, g x₁) - (x₂, g x₂) ∈ specSubgroupH0 :=
      quotHomPhi_eq_zero_iff.mp (by rw [map_sub]; change ψ x₁ - ψ x₂ = 0; rw [hψ, sub_self])
    have hv2 : (x₁, g x₁) - (x₂, g x₂) ∈ specLayer2 - specLayer2 :=
      ⟨(x₁, g x₁) - (x₂, g x₂), mem_specLayer2_iff.mpr (Or.inl hker),
       0, mem_specLayer2_iff.mpr (Or.inl (zero_mem _)), sub_zero _⟩
    have hc2 : (x₁, g x₁) - (x₂, g x₂) ∈ C - C := Set.sub_mem_sub (hg_mem x₁) (hg_mem x₂)
    have hmem0 : (x₁, g x₁) - (x₂, g x₂) = 0 :=
      Set.mem_singleton_iff.mp (h2.inter_sub_eq_singleton_zero ▸ ⟨hv2, hc2⟩)
    exact congrArg Prod.fst (sub_eq_zero.mp hmem0)
  let P : Set (ZMod 4 × ZMod 6) := quotHomPhi '' C
  have hP_range : P = Set.range ψ := by
    ext q; constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩; rw [(hC_iff x y).mp hxy]; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨(x, g x), hg_mem x, rfl⟩
  have hP_card : P.ncard = 12 := by
    rw [hP_range, ← Set.image_univ, Set.ncard_image_of_injective _ hinj_ψ,
      Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card 12]
  let Q : Set (ZMod 4 × ZMod 6) := {(0, 0), ((1 : ZMod 4), (3 : ZMod 6))}
  have hQ_card : Q.ncard = 2 := Set.ncard_pair (by decide)
  have hPQ_cov : P + Q = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
    obtain ⟨u, rfl⟩ := surjective_quotHomPhi w
    obtain ⟨v, hv, c, hc, rfl⟩ := h2.exists u
    have hqP : quotHomPhi c ∈ P := ⟨c, hc, rfl⟩
    have hqQ : quotHomPhi v ∈ Q := by
      change quotHomPhi v ∈ {_, _}; rw [← image_quotHomPhi_specLayer2]; exact ⟨v, hv, rfl⟩
    rw [map_add, add_comm (quotHomPhi v)]; exact Set.add_mem_add hqP hqQ
  have hPQ : IsDirectSum P Q := by
    let α : P × Q → ZMod 4 × ZMod 6 := fun pq ↦ pq.1.1 + pq.2.1
    have hsurj_α : Function.Surjective α := fun w ↦
      let ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp (hPQ_cov.symm ▸ Set.mem_univ w)
      ⟨(⟨p, hp⟩, ⟨q, hq⟩), hpq⟩
    have hcard_α : Fintype.card (P × Q) = Fintype.card (ZMod 4 × ZMod 6) := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hP_card, hQ_card]; decide
    obtain ⟨eqv⟩ := Fintype.truncEquivOfCardEq hcard_α
    have hbij_comp : Function.Bijective (α ∘ eqv.symm) :=
      Finite.surjective_iff_bijective.mp (hsurj_α.comp eqv.symm.surjective)
    exact isDirectSum_iff.mpr ((Function.bijective_iff_existsUnique α).mp
      (by simpa [Function.comp_def] using hbij_comp.comp eqv.bijective))
  let S : ZMod 4 → Finset (ZMod 6) := fun r ↦ Finset.univ.filter fun s ↦ (r, s) ∈ P
  have hS_card : ∀ r : ZMod 4, (S r).card = 3 := fun r ↦ by
    let fibX : Finset (ZMod 12) := Finset.univ.filter fun x ↦ quotCast4 x = r
    have hS_img : S r = fibX.image (fun x : ZMod 12 ↦ quotCast6 (x + g x)) := by
      ext s; simp only [S, fibX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        hP_range, Set.mem_range, ψ, quotHomPhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]
    have hinj_fib : Set.InjOn (fun x : ZMod 12 ↦ quotCast6 (x + g x)) (fibX : Set (ZMod 12)) :=
      fun x₁ hx₁ x₂ hx₂ hs_eq ↦ hinj_ψ (Prod.ext ((Finset.mem_filter.mp hx₁).2.trans
        (Finset.mem_filter.mp hx₂).2.symm) hs_eq)
    rw [hS_img, Finset.card_image_of_injOn hinj_fib, card_filter_quotCast4]
  have hS_mem : ∀ r : ZMod 4, ∀ s : ZMod 6, s ∈ S r ↔ s - 3 ∉ S (r - 1) := fun r s ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hmem hmem' ↦ ?_, fun hnot ↦ ?_⟩
    · have heq : (r, s) + ((0 : ZMod 4), (0 : ZMod 6)) = (r - 1, s - 3) + (1, 3) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
      exact absurd (hPQ.eq_of_add_eq hmem hmem' (Or.inl rfl) (Or.inr rfl) heq).2 (by decide)
    · obtain ⟨p, hp, q, rfl | rfl, hpq⟩ := hPQ.exists (r, s)
      · simpa using (add_zero p ▸ hpq) ▸ hp
      · have hp_eq : p = (r - 1, s - 3) := eq_sub_of_add_eq hpq
        exact False.elim (hnot (hp_eq ▸ hp))
  let e : ZMod 4 → ℕ := fun r ↦ ((S r).filter fun s : ZMod 6 ↦ s.val % 2 = 0).card
  have he_step : ∀ r : ZMod 4, e r = e (r - 1) := fun r ↦ by
    let evensPrev : Finset (ZMod 6) := (S (r - 1)).filter fun t : ZMod 6 ↦ t.val % 2 = 0
    let oddsPrev : Finset (ZMod 6) := (S (r - 1)).filter fun t : ZMod 6 ↦ ¬ t.val % 2 = 0
    let allOdds6 : Finset (ZMod 6) := Finset.univ.filter fun t : ZMod 6 ↦ ¬ t.val % 2 = 0
    have hsum_prev : e (r - 1) + oddsPrev.card = 3 := by
      have hunion : S (r - 1) = evensPrev ∪ oddsPrev := by
        ext t; simp only [evensPrev, oddsPrev, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ht ↦ if h : t.val % 2 = 0 then Or.inl ⟨ht, h⟩ else Or.inr ⟨ht, h⟩,
          fun h ↦ h.elim And.left And.left⟩
      have hc := hS_card (r - 1)
      rwa [hunion, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)] at hc
    have hallOdds_card : allOdds6.card = 3 := by decide
    have hsub_odds : oddsPrev ⊆ allOdds6 := Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hsdiff_eq : allOdds6 \ oddsPrev =
        ((S r).filter fun s : ZMod 6 ↦ s.val % 2 = 0).image (fun s : ZMod 6 ↦ s - 3) := by
      ext t; simp only [allOdds6, oddsPrev, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, not_and]
      refine ⟨fun ⟨ht_odd, ht_not⟩ ↦ ⟨t - 3, ⟨?_, (zmod6_sub_three_even_iff t).mpr ht_odd⟩,
        zmod6_sub_three_sub_three t⟩, fun ⟨s, ⟨hs_mem, hs_even⟩, hst⟩ ↦ hst ▸
          ⟨by rw [zmod6_sub_three_even_iff]; exact fun hnot ↦ hnot hs_even,
           fun hmem _ ↦ (hS_mem r s).mp hs_mem hmem⟩⟩
      rw [hS_mem r (t - 3), zmod6_sub_three_sub_three t]; exact fun hmem ↦ ht_not hmem ht_odd
    have hsdiff_card : (allOdds6 \ oddsPrev).card = e r := by
      rw [hsdiff_eq, Finset.card_image_of_injective _ sub_left_injective]
    have hsdiff_sub := Finset.card_sdiff_of_subset hsub_odds
    omega
  let Peven : Finset (ZMod 4 × ZMod 6) := Finset.univ.filter fun q ↦ q ∈ P ∧ q.2.val % 2 = 0
  have hPeven_fib : Peven.card = 4 * e 0 := by
    have hbi : Peven = Finset.univ.biUnion fun r : ZMod 4 ↦
        ({r} : Finset (ZMod 4)) ×ˢ ((S r).filter fun s : ZMod 6 ↦ s.val % 2 = 0) := by
      ext ⟨r, s⟩; simp [Peven, S, and_assoc]
    have hdisj : ((Finset.univ : Finset (ZMod 4)) : Set (ZMod 4)).PairwiseDisjoint fun r ↦
        ({r} : Finset (ZMod 4)) ×ˢ ((S r).filter fun s : ZMod 6 ↦ s.val % 2 = 0) := by
      intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨r, s⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_singleton] at h₁ h₂
      exact hne (h₁.1.symm.trans h₂.1)
    have hprod : ∀ r : ZMod 4,
        (({r} : Finset (ZMod 4)) ×ˢ ((S r).filter fun s : ZMod 6 ↦ s.val % 2 = 0)).card = e r :=
      fun r ↦ by rw [Finset.card_product, Finset.card_singleton, one_mul]
    rw [hbi, Finset.card_biUnion hdisj]; simp_rw [hprod]
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have he1 : e 1 = e 0 := by rw [he_step 1]; rfl
    have he2 : e 2 = e 1 := by rw [he_step 2]; rfl
    have he3 : e 3 = e 2 := by rw [he_step 3]; rfl
    omega
  have hPeven_six : Peven.card = 6 := by
    have himg1 : Peven =
        (Finset.univ.filter fun x : ZMod 12 ↦ (quotCast6 (x + g x)).val % 2 = 0).image ψ := by
      ext q; simp only [Peven, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        hP_range, Set.mem_range]
      exact ⟨fun ⟨⟨x, hq⟩, hev⟩ ↦ by subst hq; exact ⟨x, hev, rfl⟩,
        fun ⟨x, hev, hq⟩ ↦ by subst hq; exact ⟨⟨x, rfl⟩, hev⟩⟩
    have hfilt_eq :
        (Finset.univ.filter fun x : ZMod 12 ↦ (quotCast6 (x + g x)).val % 2 = 0) =
          Finset.univ.filter fun x : ZMod 12 ↦ (x - g x).val % 2 = 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, quotCast6_add_even_iff_sub_even]
    have himg2 :
        (Finset.univ.filter fun z : ZMod 12 ↦ z.val % 2 = 0) =
          (Finset.univ.filter fun x : ZMod 12 ↦ (x - g x).val % 2 = 0).image (fun x ↦ x - g x) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hz ↦ ?_, fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx⟩
      obtain ⟨x, hx⟩ := hbij_h.2 z; dsimp only at hx; exact ⟨x, by rwa [hx], hx⟩
    have h6 : (Finset.univ.filter fun z : ZMod 12 ↦ z.val % 2 = 0).card = 6 := by decide
    rw [himg1, Finset.card_image_of_injective _ hinj_ψ, hfilt_eq]
    rwa [himg2, Finset.card_image_of_injective _ hinj_h] at h6
  omega

/-! ### 4. Five-layer spectral set $\widetilde{A}_+$ in $\mathbb{Z}_{12}^2 \times \mathbb{Z}_5$ -/

/-- Layer index assignment $\jmath : \mathbb{Z}_5 \to \{0, 1, 2\}$ sending $0, 1, 2 \mapsto 0$,
$3 \mapsto 2$, and $4 \mapsto 1$. -/
def specLayerAssign (t : ZMod 5) : Fin 3 :=
  match t.val with | 0 | 1 | 2 => 0 | 3 => 2 | _ => 1
lemma specLayerAssign_def (t : ZMod 5) :
    specLayerAssign t = match t.val with | 0 | 1 | 2 => 0 | 3 => 2 | _ => 1 := by rfl
@[simp] lemma specLayerAssign_zero : specLayerAssign 0 = 0 := by rfl
@[simp] lemma specLayerAssign_one : specLayerAssign 1 = 0 := by rfl
@[simp] lemma specLayerAssign_two : specLayerAssign 2 = 0 := by rfl
@[simp] lemma specLayerAssign_three : specLayerAssign 3 = 2 := by rfl
@[simp] lemma specLayerAssign_four : specLayerAssign 4 = 1 := by rfl
private lemma surjective_specLayerAssign : Function.Surjective specLayerAssign := by decide
private lemma zmod5_cases (t : ZMod 5) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
  revert t; decide

/-- The $60$-element five-layer subset $\widetilde{A}_+ = \bigcup_{t \in \mathbb{Z}_5}
(V_{\jmath(t)} \times \{t\}) \subseteq \mathbb{Z}_{12}^2 \times \mathbb{Z}_5$. -/
def layeredSpectralPlus : Set ((ZMod 12 × ZMod 12) × ZMod 5) :=
  layerUnion specLayerFamily specLayerAssign
lemma layeredSpectralPlus_def :
    layeredSpectralPlus = layerUnion specLayerFamily specLayerAssign := by rfl
@[simp, grind =] lemma mem_layeredSpectralPlus_iff {p : (ZMod 12 × ZMod 12) × ZMod 5} :
    p ∈ layeredSpectralPlus ↔ p.1 ∈ specLayerFamily (specLayerAssign p.2) := mem_layerUnion_iff

/-- The five-layer set $\widetilde{A}_+$ has cardinality $60$. -/
@[simp] theorem ncard_layeredSpectralPlus : layeredSpectralPlus.ncard = 60 := by
  rw [layeredSpectralPlus_def, ncard_layerUnion ncard_specLayerFamily specLayerAssign]

/-- Explicit slab decomposition $\widetilde{A}_+ = (V_0 \times \{0, 1, 2\}) \cup
(V_1 \times \{4\}) \cup (V_2 \times \{3\})$. -/
theorem layeredSpectralPlus_eq_union :
    layeredSpectralPlus =
      specLayer0 ×ˢ {0, 1, 2} ∪ specLayer1 ×ˢ {4} ∪ specLayer2 ×ˢ {3} := by
  ext ⟨p, t⟩; rw [mem_layeredSpectralPlus_iff]
  rcases zmod5_cases t with rfl | rfl | rfl | rfl | rfl
  · simp [show (0 : ZMod 5) ≠ 4 by decide, show (0 : ZMod 5) ≠ 3 by decide]
  · simp [show (1 : ZMod 5) ≠ 4 by decide, show (1 : ZMod 5) ≠ 3 by decide]
  · simp [show (2 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide]
  · simp [show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide]
  · simp [show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]

/-- The product frequency set $\Gamma = E \times \mathbb{Z}_5 \subseteq \mathbb{Z}_{12}^2 \times
\mathbb{Z}_5$. -/
def layeredSpectrumGamma : Set ((ZMod 12 × ZMod 12) × ZMod 5) := seedGraph ×ˢ Set.univ
lemma layeredSpectrumGamma_def : layeredSpectrumGamma = seedGraph ×ˢ Set.univ := by rfl
@[simp, grind =] lemma mem_layeredSpectrumGamma_iff {q : (ZMod 12 × ZMod 12) × ZMod 5} :
    q ∈ layeredSpectrumGamma ↔ q.1 ∈ seedGraph := by simp [layeredSpectrumGamma]

/-- The product frequency set $\Gamma = E \times \mathbb{Z}_5$ has cardinality $60$. -/
@[simp] theorem ncard_layeredSpectrumGamma : layeredSpectrumGamma.ncard = 60 := by
  rw [layeredSpectrumGamma_def, Set.ncard_prod, ncard_seedGraph, Set.ncard_univ,
    Nat.card_eq_fintype_card, ZMod.card 5]

/-- The difference set $V_0 - V_1$ equals the entire group $\mathbb{Z}_{12}^2$. -/
theorem specLayer0_sub_specLayer1 : specLayer0 - specLayer1 = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun ⟨a, b⟩ ↦ Set.mem_sub.mpr
    ⟨(0, b - a), by simp, (-a, -a), by simp, ?_⟩
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> abel

/-- Every element of $\mathbb{Z}_{12}^2 \times (\mathbb{Z}_5 \setminus \{0\})$ belongs to the
difference set $\widetilde{A}_+ - \widetilde{A}_+$. -/
theorem nonzero_slabs_subset_sub_layeredSpectralPlus :
    (Set.univ : Set (ZMod 12 × ZMod 12)) ×ˢ ((Set.univ : Set (ZMod 5)) \ {0}) ⊆
      layeredSpectralPlus - layeredSpectralPlus := by
  rintro ⟨h, t⟩ ⟨_, _, ht0⟩; rw [Set.mem_singleton_iff] at ht0
  have hmem : ∀ x : ZMod 12 × ZMod 12, ∃ v₀ ∈ specLayer0, ∃ v₁ ∈ specLayer1, v₀ - v₁ = x :=
    fun x ↦ Set.mem_sub.mp (specLayer0_sub_specLayer1.symm ▸ Set.mem_univ x)
  rcases zmod5_cases t with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ht0
  · obtain ⟨v₀, hv₀, v₁, hv₁, hv⟩ := hmem h
    exact ⟨(v₀, 0), mem_layeredSpectralPlus_iff.mpr hv₀, (v₁, 4),
      mem_layeredSpectralPlus_iff.mpr hv₁, Prod.ext hv (by decide : (0 : ZMod 5) - 4 = 1)⟩
  · obtain ⟨v₀, hv₀, v₁, hv₁, hv⟩ := hmem h
    exact ⟨(v₀, 1), mem_layeredSpectralPlus_iff.mpr hv₀, (v₁, 4),
      mem_layeredSpectralPlus_iff.mpr hv₁, Prod.ext hv (by decide : (1 : ZMod 5) - 4 = 2)⟩
  · obtain ⟨v₀, hv₀, v₁, hv₁, hv⟩ := hmem h
    exact ⟨(v₀, 2), mem_layeredSpectralPlus_iff.mpr hv₀, (v₁, 4),
      mem_layeredSpectralPlus_iff.mpr hv₁, Prod.ext hv (by decide : (2 : ZMod 5) - 4 = 3)⟩
  · obtain ⟨v₀, hv₀, v₁, hv₁, hv⟩ := hmem (-h)
    refine ⟨(v₁, 4), mem_layeredSpectralPlus_iff.mpr hv₁, (v₀, 0),
      mem_layeredSpectralPlus_iff.mpr hv₀, Prod.ext ?_ (by decide : (4 : ZMod 5) - 0 = 4)⟩
    calc v₁ - v₀ = -(v₀ - v₁) := by abel
      _ = h := by rw [hv, neg_neg]

private lemma isDualSpectrum_layeredSpectralPlus_prod_univ :
    IsDualSpectrum layeredSpectralPlus
      (prodAddCharEquiv ''
        ((prodZModDualEquiv 12 12 '' seedGraph) ×ˢ (Set.univ : Set (AddChar (ZMod 5) ℂ)))) := by
  rw [layeredSpectralPlus_def]
  refine isDualSpectrum_layerUnion_prod_univ (by norm_num : 2 ≤ 5) ncard_specLayerFamily ?_
    fun i ↦ isSpectrum2D_iff.mp (isSpectrum2D_specLayerFamily_seedGraph i)
  rw [Set.ncard_image_of_injective _ (prodZModDualEquiv 12 12).injective, ncard_seedGraph]

/-- The character image of $\Gamma = E \times \mathbb{Z}_5$ is a spectrum of $\widetilde{A}_+$. -/
theorem isDualSpectrum_layeredSpectralPlus_gamma :
    IsDualSpectrum layeredSpectralPlus
      ((((prodZModDualEquiv 12 12).prodCongr (zmodAddCharEquiv 5)).trans prodAddCharEquiv) ''
        layeredSpectrumGamma) :=
  (isSpectrum2D_crtPhysicalEquiv_crtDualEquiv_iff layeredSpectralPlus layeredSpectrumGamma).mp
    (layeredSpectrumGamma_def ▸
      isSpectrum2D_crtPhysicalEquiv_of_isDualSpectrum isDualSpectrum_layeredSpectralPlus_prod_univ)

/-- The five-layer spectral set $\widetilde{A}_+$ does not tile $(\mathbb{Z}_{12} \times
\mathbb{Z}_{12}) \times \mathbb{Z}_5$ by translations. -/
theorem not_isGroupTile_layeredSpectralPlus : ¬ IsGroupTile layeredSpectralPlus := by
  rw [layeredSpectralPlus_def]
  refine not_isGroupTile_layerUnion surjective_specLayerAssign ?_ ?_
  · rw [← layeredSpectralPlus_def]; exact nonzero_slabs_subset_sub_layeredSpectralPlus
  · rintro ⟨C, hC⟩; exact not_exists_common_complement_specLayer ⟨C, hC 0, hC 1, hC 2⟩

/-- $\Gamma = E \times \mathbb{Z}_5$ is a spectrum of $\widetilde{A}_+$, whereas $\widetilde{A}_+$
does not tile $(\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times \mathbb{Z}_5$. -/
theorem isDualSpectrum_and_not_isGroupTile_layeredSpectralPlus :
    IsDualSpectrum layeredSpectralPlus
      ((((prodZModDualEquiv 12 12).prodCongr (zmodAddCharEquiv 5)).trans prodAddCharEquiv) ''
        layeredSpectrumGamma) ∧
      ¬ IsGroupTile layeredSpectralPlus :=
  ⟨isDualSpectrum_layeredSpectralPlus_gamma, not_isGroupTile_layeredSpectralPlus⟩

/-! ### 5. Chinese-remainder images $A_+, \Lambda_+$ in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ -/

/-- The $60$-element spectral subset $A_+ = \Phi(\widetilde{A}_+) \subseteq
\mathbb{Z}_{60} \times \mathbb{Z}_{12}$. -/
def spectralPlus : Set (ZMod 60 × ZMod 12) := crtPhysicalEquiv '' layeredSpectralPlus
lemma spectralPlus_def : spectralPlus = crtPhysicalEquiv '' layeredSpectralPlus := by rfl

/-- The $60$-element spectrum $\Lambda_+ = \Psi(\Gamma) \subseteq \mathbb{Z}_{60} \times
\mathbb{Z}_{12}$ of $A_+$. -/
def spectrumPlus : Set (ZMod 60 × ZMod 12) := crtDualEquiv '' layeredSpectrumGamma
lemma spectrumPlus_def : spectrumPlus = crtDualEquiv '' layeredSpectrumGamma := by rfl

/-- Explicit coordinate decomposition of $A_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$
into its three Chinese-remainder pieces. -/
theorem spectralPlus_eq_explicit :
    spectralPlus =
      {q : ZMod 60 × ZMod 12 | ∃ t ∈ ({0, 1, 2} : Set (ZMod 5)), ∃ k : ZMod 12,
        q = ((36 * t.val : ZMod 60), k)} ∪
      {q : ZMod 60 × ZMod 12 | ∃ k : ZMod 12,
        q = ((25 * k.val + 24 : ZMod 60), k)} ∪
      {q : ZMod 60 × ZMod 12 | ∃ u v : ZMod 12, (u, v) ∈ specLayer2 ∧
        q = ((25 * u.val + 48 : ZMod 60), v)} := by
  rw [spectralPlus_def, layeredSpectralPlus_eq_union, Set.image_union, Set.image_union]
  have h0 : crtPhysicalEquiv '' (specLayer0 ×ˢ ({0, 1, 2} : Set (ZMod 5))) =
      {q | ∃ t ∈ ({0, 1, 2} : Set (ZMod 5)), ∃ k : ZMod 12, q = ((36 * t.val : ZMod 60), k)} := by
    ext q; refine ⟨?_, fun ⟨t, ht, k, hq⟩ ↦ ⟨((0, k), t), ⟨by simp, ht⟩, by simp [hq]⟩⟩
    rintro ⟨⟨⟨x, k⟩, t⟩, ⟨hx, ht⟩, rfl⟩
    obtain rfl : x = 0 := mem_specLayer0_iff.mp hx
    exact ⟨t, ht, k, by simp [crtPhysicalEquiv_apply]⟩
  have h1 : crtPhysicalEquiv '' (specLayer1 ×ˢ ({4} : Set (ZMod 5))) =
      {q | ∃ k : ZMod 12, q = ((25 * k.val + 24 : ZMod 60), k)} := by
    have h4 : (36 * ((4 : ZMod 5).val : ZMod 60) : ZMod 60) = 24 := by decide
    ext q; constructor
    · rintro ⟨⟨⟨x, k⟩, t⟩, ⟨hx, ht⟩, rfl⟩
      obtain rfl : x = k := mem_specLayer1_iff.mp hx
      obtain rfl : t = 4 := Set.mem_singleton_iff.mp ht
      exact ⟨x, by rw [crtPhysicalEquiv_apply, h4]⟩
    · rintro ⟨k, rfl⟩; exact ⟨((k, k), 4), ⟨by simp, rfl⟩, by rw [crtPhysicalEquiv_apply, h4]⟩
  have h2 : crtPhysicalEquiv '' (specLayer2 ×ˢ ({3} : Set (ZMod 5))) =
      {q | ∃ u v : ZMod 12, (u, v) ∈ specLayer2 ∧ q = ((25 * u.val + 48 : ZMod 60), v)} := by
    have h3 : (36 * ((3 : ZMod 5).val : ZMod 60) : ZMod 60) = 48 := by decide
    ext q; constructor
    · rintro ⟨⟨⟨u, v⟩, t⟩, ⟨huv, ht⟩, rfl⟩
      obtain rfl : t = 3 := Set.mem_singleton_iff.mp ht
      exact ⟨u, v, huv, by rw [crtPhysicalEquiv_apply, h3]⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨((u, v), 3), ⟨huv, rfl⟩, by rw [crtPhysicalEquiv_apply, h3]⟩
  rw [h0, h1, h2]

/-- Explicit coordinate formula $\Lambda_+ = \{(5 f(y) + 12 r \bmod 60,\, y) : y \in
\mathbb{Z}_{12},\, r \in \mathbb{Z}_5\}$ for `spectrumPlus`. -/
theorem spectrumPlus_eq_explicit :
    spectrumPlus =
      {q : ZMod 60 × ZMod 12 | ∃ y : ZMod 12, ∃ r : ZMod 5,
        q = ((5 * (seedProfile y).val + 12 * r.val : ZMod 60), y)} := by
  rw [spectrumPlus_def, layeredSpectrumGamma_def]; ext q; constructor
  · rintro ⟨⟨⟨u, y⟩, r⟩, ⟨hu, _⟩, rfl⟩
    obtain rfl : u = seedProfile y := mem_seedGraph_iff.mp hu
    exact ⟨y, r, by rw [crtDualEquiv_apply]⟩
  · rintro ⟨y, r, rfl⟩
    exact ⟨((seedProfile y, y), r), ⟨by simp, Set.mem_univ _⟩, by rw [crtDualEquiv_apply]⟩

/-- The spectral set $A_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ has cardinality $60$. -/
@[simp] theorem ncard_spectralPlus : spectralPlus.ncard = 60 := by
  rw [spectralPlus_def, Set.ncard_image_of_injective _ crtPhysicalEquiv.injective,
    ncard_layeredSpectralPlus]

/-- The spectrum $\Lambda_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ has cardinality $60$.
-/
@[simp] theorem ncard_spectrumPlus : spectrumPlus.ncard = 60 := by
  rw [spectrumPlus_def, Set.ncard_image_of_injective _ crtDualEquiv.injective,
    ncard_layeredSpectrumGamma]

/-- The spectral set $A_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ is nonempty. -/
theorem nonempty_spectralPlus : spectralPlus.Nonempty :=
  ⟨crtPhysicalEquiv ((0, 0), 0), ⟨((0, 0), 0), by simp, rfl⟩⟩

/-- In $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$, $\Lambda_+$ is a spectrum of $A_+$. -/
theorem isSpectrum2D_spectralPlus_spectrumPlus : IsSpectrum2D spectralPlus spectrumPlus := by
  rw [spectralPlus_def, spectrumPlus_def, layeredSpectrumGamma_def]
  exact isSpectrum2D_crtPhysicalEquiv_of_isDualSpectrum isDualSpectrum_layeredSpectralPlus_prod_univ

/-- The subset $A_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ is spectral. -/
theorem isSpectralFinite_spectralPlus : IsSpectralFinite spectralPlus :=
  isSpectralFinite_iff_exists_isSpectrum2D.mpr
    ⟨spectrumPlus, isSpectrum2D_spectralPlus_spectrumPlus⟩

/-- The spectral subset $A_+$ does not tile $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ by
translations. -/
theorem not_isGroupTile_spectralPlus : ¬ IsGroupTile spectralPlus := by
  rw [spectralPlus_def, isGroupTile_image_addEquiv_iff crtPhysicalEquiv]
  exact not_isGroupTile_layeredSpectralPlus

/-- Explicit $60$-element sets $A_+, \Lambda_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$
such that $\Lambda_+$ is a spectrum of $A_+$ while $A_+$ does not tile $\mathbb{Z}_{60} \times
\mathbb{Z}_{12}$. -/
theorem spectralPlus_ncard_and_isSpectrum2D_and_not_isGroupTile :
    spectralPlus.ncard = 60 ∧ spectrumPlus.ncard = 60 ∧
      IsSpectrum2D spectralPlus spectrumPlus ∧ ¬ IsGroupTile spectralPlus :=
  ⟨ncard_spectralPlus, ncard_spectrumPlus,
    isSpectrum2D_spectralPlus_spectrumPlus, not_isGroupTile_spectralPlus⟩

end Papers.arxiv_2607_15632
