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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-to-Lattice Transference for Spectrality and Tiling

Finite-to-lattice transference between rank-two finite Abelian groups
$\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ and the planar integer lattice $\mathbb{Z}^2$ via the
$k \times k$ rectangular block lift $A[k] = A + Q_k \subset \mathbb{Z}^2$:

1. **Explicit torus spectrum lift (`ncard_spectrumLift`, `isZ2Spectrum_blockLift_spectrumLift`,
   `isSpectralZ2_blockLift_of_isSpectralFinite`)**: for every $k \ge 1$, lifting a finite spectrum
   $\Lambda \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ of $A$ to $\Lambda[k] \subset
   \mathbb{T}^2$ produces a spectrum of $A[k]$ of cardinality $|\Lambda|\,k^2$.
2. **Asymptotic spectral equivalence (`exists_isSpectralZ2_blockLift_iff`)**: for every nonempty
   $A \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$, there exists $k_{\mathrm{sp}} \ge 1$
   such that for all $k \ge k_{\mathrm{sp}}$, $A[k]$ is spectral in $\mathbb{Z}^2$ if and only if
   $A$ is spectral in $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$.
3. **Quantitative lattice tiling transference (`tilesZ2_blockLift_of_isGroupTile`,
   `not_tilesZ2_blockLift_of_not_isGroupTile`)**: if $A$ tiles $\mathbb{Z}_{n_1} \times
   \mathbb{Z}_{n_2}$, then $A[k]$ tiles $\mathbb{Z}^2$ for all $k \ge 1$; conversely, if nonempty
   $A$ does not tile $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$, then $A[k]$ does not tile
   $\mathbb{Z}^2$ whenever $k > \max\{2, 8 n_1 n_2 / |A|\}$.

## Main declarations

In namespace `Papers.arxiv_2607_15632`:

- `ncard_spectrumLift`
- `isZ2Spectrum_blockLift_spectrumLift`
- `isSpectralZ2_blockLift_of_isSpectralFinite`
- `exists_isSpectralZ2_blockLift_iff`
- `tilesZ2_blockLift_of_isGroupTile`
- `not_tilesZ2_blockLift_of_not_isGroupTile`

## Source correspondence

`Fuglede-dim2-0715.tex` (`arXiv:2607.15632v1`):
- §2 (`\label{sec-pre}`, `\label{prop:transference}` part (i), `\eqref{eq:explicit-spectrum-lift}`,
  lines 146–149, 170–180): `ncard_spectrumLift`, `isZ2Spectrum_blockLift_spectrumLift`,
  `isSpectralZ2_blockLift_of_isSpectralFinite`, `exists_isSpectralZ2_blockLift_iff`.
- §2 (`\label{sec-pre}`, `\label{prop:transference}` part (ii), `\eqref{eq:alpha-k}`,
  `\eqref{eq:sigma-count}`, `\eqref{eq:ring-count}`, `\eqref{eq:uncovered-corner-ineq}`,
  `\eqref{eq:cell-inside-window}`, `\eqref{eq:truncated-periodic-agreement}`, lines 150–153,
  181–280): `tilesZ2_blockLift_of_isGroupTile`, `not_tilesZ2_blockLift_of_not_isGroupTile`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2607_15632

/-! ### 1. Explicit spectrum lift and forward lattice spectrality -/

section SpectrumLift

private lemma add_mul_inj_of_lt {n a a' j j' : ℕ} (ha : a < n) (ha' : a' < n)
    (h : a + n * j = a' + n * j') : a = a' ∧ j = j' := by
  have hn : 0 < n := (Nat.zero_le a).trans_lt ha
  have hm := congrArg (· % n) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hm
  have hd := congrArg (· / n) h
  rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add, zero_add] at hd
  exact ⟨hm, hd⟩

private lemma spectrumCoord_mem_Ico {n k a s : ℕ} (hk : 1 ≤ k) (ha : a < n) (hs : s < k) :
    ((a : ℝ) + (s : ℝ) / (k : ℝ)) / (n : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs_div : (s : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hs)
  have ha_le : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  refine ⟨by positivity, ?_⟩; rw [zero_add, div_lt_one hn_pos]; linarith

private lemma spectrumCoord_inj {n k a a' s s' : ℕ} (hk : 1 ≤ k)
    (ha : a < n) (ha' : a' < n) (hs : s < k) (hs' : s' < k)
    (heq : (((a : ℝ) + (s : ℝ) / (k : ℝ)) / (n : ℝ) : AddCircle (1 : ℝ)) =
      (((a' : ℝ) + (s' : ℝ) / (k : ℝ)) / (n : ℝ) : AddCircle (1 : ℝ))) :
    a = a' ∧ s = s' := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (spectrumCoord_mem_Ico hk ha hs) (spectrumCoord_mem_Ico hk ha' hs')).mp heq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.zero_le a).trans_lt ha).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (s : ℝ) + (k : ℝ) * (a : ℝ) = (s' : ℝ) + (k : ℝ) * (a' : ℝ) := by
    field_simp [hn_ne, hk_ne] at hreal; linarith
  obtain ⟨rfl, rfl⟩ := add_mul_inj_of_lt hs hs' (by exact_mod_cast hmul); exact ⟨rfl, rfl⟩

/-- For nonzero moduli $n_1, n_2$ and $k \ge 1$, the lifted torus set `spectrumLift Λ k` has
cardinality $|\Lambda|\,k^2$. -/
theorem ncard_spectrumLift {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (Λ : Set (ZMod n₁ × ZMod n₂)) {k : ℕ} (hk : 1 ≤ k) :
    (spectrumLift Λ k).ncard = Λ.ncard * k ^ 2 := by
  let S : Set ((ZMod n₁ × ZMod n₂) × (ℕ × ℕ)) :=
    Λ ×ˢ ((Finset.range k ×ˢ Finset.range k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
  let ψ : (ZMod n₁ × ZMod n₂) × (ℕ × ℕ) → UnitAddTorus (Fin 2) := fun p ↦
    ![(((p.1.1.val : ℝ) + (p.2.1 : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
      (((p.1.2.val : ℝ) + (p.2.2 : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))]
  have himg : spectrumLift Λ k = ψ '' S := by
    ext u; simp only [mem_spectrumLift_iff, S, Set.mem_image, Set.mem_prod, Finset.mem_coe,
      Finset.mem_product, Finset.mem_range, ψ]
    exact ⟨fun ⟨l, hl, s₁, hs₁, s₂, hs₂, hu⟩ ↦ ⟨(l, (s₁, s₂)), ⟨hl, hs₁, hs₂⟩, hu.symm⟩,
      fun ⟨⟨l, s₁, s₂⟩, ⟨hl, hs₁, hs₂⟩, hu⟩ ↦ ⟨l, hl, s₁, hs₁, s₂, hs₂, hu.symm⟩⟩
  have hinj : Set.InjOn ψ S := by
    rintro ⟨l, s₁, s₂⟩ hmem ⟨l', s₁', s₂'⟩ hmem' heq
    obtain ⟨_, hs₁, hs₂⟩ : l ∈ Λ ∧ s₁ < k ∧ s₂ < k := by simpa [S] using hmem
    obtain ⟨_, hs₁', hs₂'⟩ : l' ∈ Λ ∧ s₁' < k ∧ s₂' < k := by simpa [S] using hmem'
    have hc0 := congrFun heq 0; have hc1 := congrFun heq 1
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    obtain ⟨hl1, rfl⟩ := spectrumCoord_inj hk l.1.val_lt l'.1.val_lt hs₁ hs₁' hc0
    obtain ⟨hl2, rfl⟩ := spectrumCoord_inj hk l.2.val_lt l'.2.val_lt hs₂ hs₂' hc1
    exact Prod.ext (Prod.ext (ZMod.val_injective n₁ hl1) (ZMod.val_injective n₂ hl2)) rfl
  rw [himg, hinj.ncard_image, Set.ncard_prod, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_range, sq]

private def blockLiftMap {n₁ n₂ : ℕ} (p : (ZMod n₁ × ZMod n₂) × (ℕ × ℕ)) : Fin 2 → ℤ :=
  zmodPairRep p.1 + ![(n₁ * p.2.1 : ℤ), (n₂ * p.2.2 : ℤ)]
private lemma blockLiftMap_injective {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] :
    Function.Injective (@blockLiftMap n₁ n₂) := by
  rintro ⟨a, j₁, j₂⟩ ⟨a', j₁', j₂'⟩ heq
  have hc0 := congrFun heq 0; have hc1 := congrFun heq 1
  simp only [blockLiftMap, Pi.add_apply, zmodPairRep_apply_zero, zmodPairRep_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  obtain ⟨ha1, rfl⟩ := add_mul_inj_of_lt a.1.val_lt a'.1.val_lt (by exact_mod_cast hc0)
  obtain ⟨ha2, rfl⟩ := add_mul_inj_of_lt a.2.val_lt a'.2.val_lt (by exact_mod_cast hc1)
  exact Prod.ext (Prod.ext (ZMod.val_injective n₁ ha1) (ZMod.val_injective n₂ ha2)) rfl
private lemma mFourier_fin_two (v : Fin 2 → ℤ) (w : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier v w = fourier (v 0) (w 0) * fourier (v 1) (w 1) :=
  Fin.prod_univ_two fun i ↦ fourier (v i) (w i)
private lemma fourier_nat_mul (n j : ℕ) (u : AddCircle (1 : ℝ)) :
    fourier ((n : ℤ) * (j : ℤ)) u = fourier (n : ℤ) u ^ j := by
  rw [fourier_apply, fourier_apply,
    show ((n : ℤ) * (j : ℤ)) • u = j • ((n : ℤ) • u) by rw [← natCast_zsmul, smul_smul, mul_comm],
    AddCircle.toCircle_nsmul, Circle.coe_pow]
private lemma fourier_one_nsmul (j : ℕ) (u : AddCircle (1 : ℝ)) :
    fourier 1 (j • u) = fourier 1 u ^ j := by
  rw [fourier_apply, fourier_apply, one_smul, one_smul, AddCircle.toCircle_nsmul, Circle.coe_pow]
private lemma fourier_one_eq_one_iff (u : AddCircle (1 : ℝ)) : fourier 1 u = 1 ↔ u = 0 := by
  refine ⟨fun h ↦ AddCircle.injective_toCircle one_ne_zero ?_, fun h ↦ h ▸ fourier_eval_zero 1⟩
  rw [fourier_apply, one_smul] at h; rw [AddCircle.toCircle_zero]; exact Subtype.ext h
private lemma coe_intCast_addCircle_one (m : ℤ) : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩

private lemma sum_fourier_natCast_div_eq {n : ℕ} [NeZero n] (k : ℕ) (d : ℤ) (Δ : ℝ) :
    (∑ j ∈ Finset.range k,
        fourier (n : ℤ) ((((d : ℝ) + Δ) / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) ^ j) =
      ∑ j ∈ Finset.range k, fourier 1 (Δ : AddCircle (1 : ℝ)) ^ j := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ j) ?_
  rw [fourier_apply, fourier_apply, one_smul, natCast_zsmul, ← QuotientAddGroup.mk_nsmul,
    nsmul_eq_mul, show (n : ℝ) * (((d : ℝ) + Δ) / (n : ℝ)) = (d : ℝ) + Δ by field_simp [hn_ne],
    QuotientAddGroup.mk_add, coe_intCast_addCircle_one, zero_add]

private lemma finsum_blockLift_mFourier {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (A : Set (ZMod n₁ × ZMod n₂)) [Fintype A] (k : ℕ) (w : UnitAddTorus (Fin 2)) :
    (∑ᶠ m ∈ blockLift A k, UnitAddTorus.mFourier m w) =
      (∑ a ∈ A.toFinset, UnitAddTorus.mFourier (zmodPairRep a) w) *
        (∑ j₁ ∈ Finset.range k, fourier (n₁ : ℤ) (w 0) ^ j₁) *
        (∑ j₂ ∈ Finset.range k, fourier (n₂ : ℤ) (w 1) ^ j₂) := by
  classical
  let S : Finset ((ZMod n₁ × ZMod n₂) × (ℕ × ℕ)) :=
    A.toFinset ×ˢ (Finset.range k ×ˢ Finset.range k)
  have hset : blockLift A k = ((S.image blockLiftMap : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext v; simp only [blockLift_def, Set.mem_add, Set.mem_image, mem_blockGrid_iff,
      Finset.coe_image, Finset.mem_coe, S, Finset.mem_product, Set.mem_toFinset, Finset.mem_range,
      blockLiftMap]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨j₁, hj₁, j₂, hj₂, rfl⟩, hsum⟩ ↦
        ⟨(a, (j₁, j₂)), ⟨ha, hj₁, hj₂⟩, hsum⟩,
      fun ⟨⟨a, j₁, j₂⟩, ⟨ha, hj₁, hj₂⟩, hsum⟩ ↦
        ⟨zmodPairRep a, ⟨a, ha, rfl⟩, _, ⟨j₁, hj₁, j₂, hj₂, rfl⟩, hsum⟩⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (fun _ _ _ _ h ↦ blockLiftMap_injective h)]
  dsimp only [S]; rw [Finset.sum_product]; simp_rw [Finset.sum_product]
  have hterm : ∀ a : ZMod n₁ × ZMod n₂, ∀ j₁ j₂ : ℕ,
      UnitAddTorus.mFourier (blockLiftMap (a, (j₁, j₂))) w =
        UnitAddTorus.mFourier (zmodPairRep a) w *
          (fourier (n₁ : ℤ) (w 0) ^ j₁ * fourier (n₂ : ℤ) (w 1) ^ j₂) := fun a j₁ j₂ ↦ by
    rw [blockLiftMap, UnitAddTorus.mFourier_add, mFourier_fin_two ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)] w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      fourier_nat_mul, fourier_nat_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

private lemma mFourier_zmodPairRep_eq_prodZModDualEquiv_mul_exp
    {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (a : ZMod n₁ × ZMod n₂) (d₁ d₂ : ℤ) (Δ₁ Δ₂ : ℝ) :
    UnitAddTorus.mFourier (zmodPairRep a)
        ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
          (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))] =
      prodZModDualEquiv n₁ n₂ ((d₁ : ZMod n₁), (d₂ : ZMod n₂)) a *
        Complex.exp (Complex.I *
          ((2 * Real.pi * ((a.1.val : ℝ) / (n₁ : ℝ) * Δ₁ +
            (a.2.val : ℝ) / (n₂ : ℝ) * Δ₂)) : ℝ)) := by
  rw [mFourier_fin_two, zmodPairRep_apply_zero, zmodPairRep_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    fourier_coe_apply, fourier_coe_apply, prodZModDualEquiv_apply]
  have h1 : ZMod.stdAddChar ((d₁ : ZMod n₁) * a.1) =
      Complex.exp (2 * Real.pi * Complex.I * ((d₁ * (a.1.val : ℤ) : ℤ) : ℂ) / (n₁ : ℂ)) := by
    rw [show (d₁ : ZMod n₁) * a.1 = ((d₁ * (a.1.val : ℤ) : ℤ) : ZMod n₁) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
  have h2 : ZMod.stdAddChar ((d₂ : ZMod n₂) * a.2) =
      Complex.exp (2 * Real.pi * Complex.I * ((d₂ * (a.2.val : ℤ) : ℤ) : ℂ) / (n₂ : ℂ)) := by
    rw [show (d₂ : ZMod n₂) * a.2 = ((d₂ * (a.2.val : ℤ) : ℤ) : ZMod n₂) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
  rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma geom_sum_fourier_eq_zero_of_ne {k s₁ s₂ : ℕ} (hs₁ : s₁ < k) (hs₂ : s₂ < k)
    (hne : s₁ ≠ s₂) :
    (∑ j ∈ Finset.range k,
      fourier 1 ((((s₂ : ℝ) - (s₁ : ℝ)) / (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) ^ j) = 0 := by
  have hk_pos : 0 < k := (Nat.zero_le s₁).trans_lt hs₁
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let v : AddCircle (1 : ℝ) := ((((s₂ : ℝ) - (s₁ : ℝ)) / (k : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hv_pow : fourier 1 v ^ k = 1 := by
    rw [← fourier_one_nsmul]
    have hksmul : k • v = ((((s₂ : ℤ) - (s₁ : ℤ) : ℤ) : ℝ) : AddCircle (1 : ℝ)) := by
      dsimp only [v]; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      congr 1; push_cast; field_simp [hk_ne]
    rw [hksmul, coe_intCast_addCircle_one, fourier_eval_zero]
  have hv_ne : fourier 1 v ≠ 1 := by
    intro hv1; have hv0 : v = 0 := (fourier_one_eq_one_iff v).mp hv1
    dsimp only [v] at hv0; rw [AddCircle.coe_eq_zero_iff] at hv0
    obtain ⟨m, hm⟩ := hv0; rw [zsmul_one] at hm
    have hmk : (m : ℝ) * (k : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := by
      have h1 := congrArg (fun x : ℝ ↦ x * (k : ℝ)) hm; rwa [div_mul_cancel₀ _ hk_ne] at h1
    have hmz : m * (k : ℤ) = (s₂ : ℤ) - (s₁ : ℤ) := by exact_mod_cast hmk
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · nlinarith
      · rfl
      · nlinarith
    rw [hm0, zero_mul] at hmz; exact hne (by omega)
  have hgeom := geom_sum_mul (fourier 1 v) k
  rw [hv_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hv_ne)

/-- For nonzero moduli $n_1, n_2$ and $k \ge 1$, if $\Lambda$ is a spectrum of $A$ in
$\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$, then `spectrumLift Λ k` is a spectrum of
`blockLift A k` in $\mathbb{Z}^2$. -/
theorem isZ2Spectrum_blockLift_spectrumLift {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A Λ : Set (ZMod n₁ × ZMod n₂)} (hΛ : IsSpectrum2D A Λ) {k : ℕ} (hk : 1 ≤ k) :
    IsZ2Spectrum (blockLift A k) (spectrumLift Λ k) := by
  classical
  obtain ⟨hcard, horth⟩ := isSpectrum2D_iff_ncard_and_fourierInd.mp hΛ
  rw [isZ2Spectrum_iff_ncard_and_finsum_eq_zero]
  refine ⟨finite_blockLift A k, finite_spectrumLift Λ k,
    by rw [ncard_spectrumLift Λ hk, ncard_blockLift, hcard], ?_⟩
  intro u₁ hu₁ u₂ hu₂ hne
  obtain ⟨l₁, hl₁, s₁₁, hs₁₁, s₁₂, hs₁₂, rfl⟩ := mem_spectrumLift_iff.mp hu₁
  obtain ⟨l₂, hl₂, s₂₁, hs₂₁, s₂₂, hs₂₂, rfl⟩ := mem_spectrumLift_iff.mp hu₂
  let d₁ : ℤ := (l₂.1.val : ℤ) - (l₁.1.val : ℤ)
  let d₂ : ℤ := (l₂.2.val : ℤ) - (l₁.2.val : ℤ)
  let Δ₁ : ℝ := ((s₂₁ : ℝ) - (s₁₁ : ℝ)) / (k : ℝ)
  let Δ₂ : ℝ := ((s₂₂ : ℝ) - (s₁₂ : ℝ)) / (k : ℝ)
  have hw : (![(((l₂.1.val : ℝ) + (s₂₁ : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
        (((l₂.2.val : ℝ) + (s₂₂ : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))] -
      ![(((l₁.1.val : ℝ) + (s₁₁ : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
        (((l₁.2.val : ℝ) + (s₁₂ : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))]) =
      ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
        (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))] := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← QuotientAddGroup.mk_sub, d₁, d₂, Δ₁, Δ₂] <;>
      congr 1 <;> push_cast <;> ring
  rw [finsum_blockLift_mFourier A k, hw]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sum_fourier_natCast_div_eq k d₁ Δ₁, sum_fourier_natCast_div_eq k d₂ Δ₂]
  by_cases hs1 : s₁₁ ≠ s₂₁
  · rw [geom_sum_fourier_eq_zero_of_ne hs₁₁ hs₂₁ hs1, mul_zero, zero_mul]
  · push Not at hs1
    by_cases hs2 : s₁₂ ≠ s₂₂
    · rw [geom_sum_fourier_eq_zero_of_ne hs₁₂ hs₂₂ hs2, mul_zero]
    · push Not at hs2; subst hs1; subst hs2
      have hl_ne : l₁ ≠ l₂ := fun hll ↦ hne (by rw [hll])
      have hΔ0 : Δ₁ = 0 ∧ Δ₂ = 0 := ⟨by simp [Δ₁], by simp [Δ₂]⟩
      have hAsum : (∑ a ∈ A.toFinset, UnitAddTorus.mFourier (zmodPairRep a)
          ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
            (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))]) = 0 := by
        have hterm : ∀ a : ZMod n₁ × ZMod n₂,
            UnitAddTorus.mFourier (zmodPairRep a)
              ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
                (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))] =
              prodZModDualEquiv n₁ n₂ (l₂ - l₁) a := fun a ↦ by
          rw [mFourier_zmodPairRep_eq_prodZModDualEquiv_mul_exp, hΔ0.1, hΔ0.2]
          have hd : ((d₁ : ZMod n₁), (d₂ : ZMod n₂)) = l₂ - l₁ := by
            dsimp only [d₁, d₂]; ext <;> push_cast <;> simp
          rw [hd]; simp
        simp_rw [hterm, ← charSum_eq_sum_toFinset, ← fourierInd_def]
        exact horth l₁ hl₁ l₂ hl₂ hl_ne
      rw [hAsum, zero_mul, zero_mul]

/-- For nonzero moduli $n_1, n_2$ and $k \ge 1$, if $A \subseteq \mathbb{Z}_{n_1} \times
\mathbb{Z}_{n_2}$ is spectral, then `blockLift A k` is spectral in $\mathbb{Z}^2$. -/
theorem isSpectralZ2_blockLift_of_isSpectralFinite {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A : Set (ZMod n₁ × ZMod n₂)} (hA : IsSpectralFinite A) {k : ℕ} (hk : 1 ≤ k) :
    IsSpectralZ2 (blockLift A k) := by
  obtain ⟨Λ, hΛ⟩ := isSpectralFinite_iff_exists_isSpectrum2D.mp hA
  exact isSpectralZ2_iff.mpr ⟨spectrumLift Λ k, isZ2Spectrum_blockLift_spectrumLift hΛ hk⟩

end SpectrumLift

/-! ### 2. Asymptotic spectral equivalence for block lifts -/

section SpectralTransference

private noncomputable def torusRep (u : AddCircle (1 : ℝ)) : ℝ :=
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  (AddCircle.equivIco (1 : ℝ) (0 : ℝ) u).1
private lemma coe_torusRep (u : AddCircle (1 : ℝ)) : (torusRep u : AddCircle (1 : ℝ)) = u := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) (y := u)
private lemma torusRep_nonneg (u : AddCircle (1 : ℝ)) : 0 ≤ torusRep u := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact (AddCircle.equivIco (1 : ℝ) (0 : ℝ) u).2.1
private noncomputable def freqQuot (n k : ℕ) (u : AddCircle (1 : ℝ)) : ℕ :=
  ⌊((k * n : ℕ) : ℝ) * torusRep u⌋₊
private noncomputable def freqIdx (n k : ℕ) (u : AddCircle (1 : ℝ)) : ℕ := freqQuot n k u / k
private noncomputable def freqMod (n k : ℕ) (u : AddCircle (1 : ℝ)) : ZMod n :=
  (freqIdx n k u : ZMod n)
private noncomputable def freqCell (n k : ℕ) (u : AddCircle (1 : ℝ)) : ℕ := freqQuot n k u % k
private noncomputable def freqRem (n k : ℕ) (u : AddCircle (1 : ℝ)) : ℝ :=
  (n : ℝ) * torusRep u - (freqIdx n k u : ℝ) - (freqCell n k u : ℝ) / (k : ℝ)
private lemma freqCell_lt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (u : AddCircle (1 : ℝ)) :
    freqCell n k u < k := Nat.mod_lt _ (by omega)

private lemma freqRem_bounds (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (u : AddCircle (1 : ℝ)) :
    0 ≤ freqRem n k u ∧ freqRem n k u < 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx_nn : 0 ≤ ((k * n : ℕ) : ℝ) * torusRep u :=
    mul_nonneg (Nat.cast_nonneg _) (torusRep_nonneg u)
  have hfl_le : (freqQuot n k u : ℝ) ≤ ((k * n : ℕ) : ℝ) * torusRep u := Nat.floor_le hx_nn
  have hlt_fl : ((k * n : ℕ) : ℝ) * torusRep u < (freqQuot n k u : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdivmod : (k : ℝ) * (freqIdx n k u : ℝ) + (freqCell n k u : ℝ) = (freqQuot n k u : ℝ) := by
    dsimp only [freqIdx, freqCell]; exact_mod_cast Nat.div_add_mod (freqQuot n k u) k
  have hkrem : (k : ℝ) * freqRem n k u =
      ((k * n : ℕ) : ℝ) * torusRep u - (freqQuot n k u : ℝ) := by
    dsimp only [freqRem]; push_cast at hx_nn hfl_le hlt_fl ⊢
    calc (k : ℝ) * ((n : ℝ) * torusRep u - (freqIdx n k u : ℝ) - (freqCell n k u : ℝ) / (k : ℝ))
        = (k : ℝ) * (n : ℝ) * torusRep u -
            ((k : ℝ) * (freqIdx n k u : ℝ) + (k : ℝ) * ((freqCell n k u : ℝ) / (k : ℝ))) := by ring
      _ = (k : ℝ) * (n : ℝ) * torusRep u - (freqQuot n k u : ℝ) := by
            rw [mul_div_cancel₀ _ hk_pos.ne', hdivmod]
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) hk_pos, (lt_div_iff₀' hk_pos).mpr (by linarith)⟩

private lemma sub_torusRep_of_freqCell_eq (n : ℕ) [NeZero n] {k : ℕ}
    {u₁ u₂ : AddCircle (1 : ℝ)} (hcell : freqCell n k u₁ = freqCell n k u₂) :
    torusRep u₂ - torusRep u₁ =
      ((((freqIdx n k u₂ : ℤ) - (freqIdx n k u₁ : ℤ) : ℤ) : ℝ) +
        (freqRem n k u₂ - freqRem n k u₁)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  dsimp only [freqRem]; rw [hcell]; push_cast; field_simp [hn_ne]; ring

private lemma geom_sum_fourier_ne_zero_of_abs_lt {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ}
    (hΔ : |Δ| < 1 / (k : ℝ)) :
    (∑ j ∈ Finset.range k, fourier 1 (Δ : AddCircle (1 : ℝ)) ^ j) ≠ 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let z : ℂ := fourier 1 (Δ : AddCircle (1 : ℝ))
  by_cases hz1 : z = 1
  · change (∑ j ∈ Finset.range k, z ^ j) ≠ 0
    simp only [hz1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_ne_zero]; omega
  · intro hsum
    have hgeom := geom_sum_mul z k
    rw [hsum, zero_mul] at hgeom
    have hzk : z ^ k = 1 := sub_eq_zero.mp hgeom.symm
    dsimp only [z] at hzk
    rw [← fourier_one_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      fourier_one_eq_one_iff, AddCircle.coe_eq_zero_iff] at hzk
    obtain ⟨m, hm⟩ := hzk; rw [zsmul_one] at hm
    have habs : |(m : ℝ)| < 1 := by
      rw [hm, abs_mul, abs_of_pos hk_pos]; exact (lt_div_iff₀' hk_pos).mp hΔ
    have hm_lt1 : m < 1 := by exact_mod_cast (abs_lt.mp habs).2
    have hm_gt : -1 < m := by exact_mod_cast (abs_lt.mp habs).1
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero] at hm
    have hΔ0 : Δ = 0 := (mul_eq_zero.mp hm.symm).resolve_left hk_pos.ne'
    apply hz1; dsimp only [z]; rw [hΔ0, QuotientAddGroup.mk_zero, fourier_eval_zero]

private lemma norm_fourierInd_le_of_sum_mFourier_eq_zero {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (A : Set (ZMod n₁ × ZMod n₂)) [Fintype A] {k : ℕ} {d₁ d₂ : ℤ} {Δ₁ Δ₂ : ℝ}
    (hΔ₁ : |Δ₁| < 1 / (k : ℝ)) (hΔ₂ : |Δ₂| < 1 / (k : ℝ))
    (hAsum : (∑ a ∈ A.toFinset, UnitAddTorus.mFourier (zmodPairRep a)
      ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
        (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))]) = 0) :
    ‖fourierInd A ((d₁ : ZMod n₁), (d₂ : ZMod n₂))‖ ≤ 4 * Real.pi * (A.ncard : ℝ) / (k : ℝ) := by
  let ξ : ZMod n₁ × ZMod n₂ := ((d₁ : ZMod n₁), (d₂ : ZMod n₂))
  let θ : ZMod n₁ × ZMod n₂ → ℝ := fun a ↦
    2 * Real.pi * ((a.1.val : ℝ) / (n₁ : ℝ) * Δ₁ + (a.2.val : ℝ) / (n₂ : ℝ) * Δ₂)
  simp_rw [mFourier_zmodPairRep_eq_prodZModDualEquiv_mul_exp] at hAsum
  have hdiff_sum : fourierInd A ξ =
      ∑ a ∈ A.toFinset, prodZModDualEquiv n₁ n₂ ξ a *
        (1 - Complex.exp (Complex.I * (θ a : ℂ))) := by
    rw [fourierInd_def, charSum_eq_sum_toFinset]
    calc (∑ a ∈ A.toFinset, prodZModDualEquiv n₁ n₂ ξ a)
        = (∑ a ∈ A.toFinset, prodZModDualEquiv n₁ n₂ ξ a) -
            ∑ a ∈ A.toFinset, prodZModDualEquiv n₁ n₂ ξ a *
              Complex.exp (Complex.I * (θ a : ℂ)) := by rw [hAsum, sub_zero]
      _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hdiff_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ a ∈ A.toFinset,
      ‖prodZModDualEquiv n₁ n₂ ξ a * (1 - Complex.exp (Complex.I * (θ a : ℂ)))‖ ≤
        4 * Real.pi / (k : ℝ) := by
    intro a _
    rw [norm_mul, (prodZModDualEquiv n₁ n₂ ξ).norm_apply, one_mul, norm_sub_rev]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]
    have ha1_le : |(a.1.val : ℝ) / (n₁ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast a.1.val_lt.le) (by positivity)
    have ha2_le : |(a.2.val : ℝ) / (n₂ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast a.2.val_lt.le) (by positivity)
    have hsum_abs : |(a.1.val : ℝ) / (n₁ : ℝ) * Δ₁ + (a.2.val : ℝ) / (n₂ : ℝ) * Δ₂| ≤
        2 / (k : ℝ) := by
      calc |(a.1.val : ℝ) / (n₁ : ℝ) * Δ₁ + (a.2.val : ℝ) / (n₂ : ℝ) * Δ₂|
          ≤ |(a.1.val : ℝ) / (n₁ : ℝ) * Δ₁| + |(a.2.val : ℝ) / (n₂ : ℝ) * Δ₂| := abs_add_le _ _
        _ = |(a.1.val : ℝ) / (n₁ : ℝ)| * |Δ₁| + |(a.2.val : ℝ) / (n₂ : ℝ)| * |Δ₂| := by
              rw [abs_mul, abs_mul]
        _ ≤ 1 * (1 / (k : ℝ)) + 1 * (1 / (k : ℝ)) := by gcongr
        _ = 2 / (k : ℝ) := by ring
    dsimp only [θ]; rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact (mul_le_mul_of_nonneg_left hsum_abs Real.two_pi_pos.le).trans_eq (by ring)
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card', nsmul_eq_mul]; exact le_of_eq (by ring)

/-- For every nonempty subset $A \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ with nonzero
moduli $n_1, n_2$, there exists $k_{\mathrm{sp}} \ge 1$ such that for all $k \ge k_{\mathrm{sp}}$,
`blockLift A k` is spectral in $\mathbb{Z}^2$ if and only if $A$ is spectral in
$\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$. -/
theorem exists_isSpectralZ2_blockLift_iff {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A : Set (ZMod n₁ × ZMod n₂)} (hA : A.Nonempty) :
    ∃ k_sp : ℕ, 1 ≤ k_sp ∧ ∀ k ≥ k_sp,
      (IsSpectralZ2 (blockLift A k) ↔ IsSpectralFinite A) := by
  classical
  let M : ℕ := A.ncard
  have hM_pos : 0 < M := (Set.ncard_pos A.toFinite).mpr hA
  let NZ : Finset (ZMod n₁ × ZMod n₂) := Finset.univ.filter fun ξ ↦ fourierInd A ξ ≠ 0
  have h0_mem : (0 : ZMod n₁ × ZMod n₂) ∈ NZ := by
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, fourierInd_zero]
    exact Nat.cast_ne_zero.mpr hM_pos.ne'
  have hNZ_ne : (NZ.image fun ξ ↦ ‖fourierInd A ξ‖).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ h0_mem⟩
  let ε₀ : ℝ := (NZ.image fun ξ ↦ ‖fourierInd A ξ‖).min' hNZ_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]; intro y hy; obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hy
    exact norm_pos_iff.mpr (Finset.mem_filter.mp hξ).2
  have hzero_of_lt : ∀ ξ : ZMod n₁ × ZMod n₂, ‖fourierInd A ξ‖ < ε₀ → fourierInd A ξ = 0 := by
    intro ξ hlt; by_contra hne
    have hmem : ‖fourierInd A ξ‖ ∈ NZ.image fun ζ ↦ ‖fourierInd A ζ‖ :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact not_le_of_gt hlt (Finset.min'_le _ _ hmem)
  let k_sp : ℕ := max 1 (⌈4 * Real.pi * (M : ℝ) / ε₀⌉₊ + 1)
  refine ⟨k_sp, le_max_left 1 _, fun k hk ↦ ⟨fun hspec ↦ ?_, fun hfin ↦
    isSpectralZ2_blockLift_of_isSpectralFinite hfin ((le_max_left 1 _).trans hk)⟩⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hbound_k : 4 * Real.pi * (M : ℝ) / (k : ℝ) < ε₀ := by
    have hlt_k : 4 * Real.pi * (M : ℝ) / ε₀ < (k : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (le_max_right 1 _).trans hk)
    rw [div_lt_iff₀ hk_pos]; linarith [(div_lt_iff₀ hε₀_pos).mp hlt_k]
  have : NeZero k := ⟨by omega⟩
  obtain ⟨Λ_k, hΛ_k⟩ := isSpectralZ2_iff.mp hspec
  obtain ⟨_, hΛ_fin, hΛ_card, hΛ_orth⟩ := isZ2Spectrum_iff_ncard_and_finsum_eq_zero.mp hΛ_k
  rw [ncard_blockLift] at hΛ_card
  let cellIdx : UnitAddTorus (Fin 2) → Fin k × Fin k := fun u ↦
    (⟨freqCell n₁ k (u 0), freqCell_lt n₁ hk1 (u 0)⟩,
     ⟨freqCell n₂ k (u 1), freqCell_lt n₂ hk1 (u 1)⟩)
  let L : Finset (UnitAddTorus (Fin 2)) := hΛ_fin.toFinset
  let fib : Fin k × Fin k → Finset (UnitAddTorus (Fin 2)) :=
    fun c ↦ L.filter fun u ↦ cellIdx u = c
  have hfib_sum : (∑ c : Fin k × Fin k, (fib c).card) = M * k ^ 2 := by
    have hL_card : L.card = M * k ^ 2 := by
      rw [← Set.ncard_eq_toFinset_card Λ_k hΛ_fin, hΛ_card]
    have hbij : L = Finset.univ.biUnion fib := by ext u; simp [fib]
    rw [← hL_card, hbij, Finset.card_biUnion]
    intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hex_c : ∃ c : Fin k × Fin k, M ≤ (fib c).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ hlt c
    simp only [hfib_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at hsum_lt
    nlinarith [sq k]
  obtain ⟨c₀, hc₀⟩ := hex_c
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hc₀
  let μ : UnitAddTorus (Fin 2) → ZMod n₁ × ZMod n₂ := fun u ↦
    (freqMod n₁ k (u 0), freqMod n₂ k (u 1))
  have hS₀_mem : ∀ u ∈ S₀, u ∈ Λ_k ∧ cellIdx u = c₀ := fun u hu ↦ by
    have hf := Finset.mem_filter.mp (hS₀_sub hu)
    exact ⟨hΛ_fin.mem_toFinset.mp hf.1, hf.2⟩
  have hkey : ∀ u₁ ∈ S₀, ∀ u₂ ∈ S₀, u₁ ≠ u₂ → fourierInd A (μ u₂ - μ u₁) = 0 := by
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨hu₁Λ, hc₁⟩ := hS₀_mem u₁ hu₁
    obtain ⟨hu₂Λ, hc₂⟩ := hS₀_mem u₂ hu₂
    have hcell1 : freqCell n₁ k (u₁ 0) = freqCell n₁ k (u₂ 0) :=
      congrArg (fun p : Fin k × Fin k ↦ p.1.val) (hc₁.trans hc₂.symm)
    have hcell2 : freqCell n₂ k (u₁ 1) = freqCell n₂ k (u₂ 1) :=
      congrArg (fun p : Fin k × Fin k ↦ p.2.val) (hc₁.trans hc₂.symm)
    let d₁ : ℤ := (freqIdx n₁ k (u₂ 0) : ℤ) - (freqIdx n₁ k (u₁ 0) : ℤ)
    let d₂ : ℤ := (freqIdx n₂ k (u₂ 1) : ℤ) - (freqIdx n₂ k (u₁ 1) : ℤ)
    let Δ₁ : ℝ := freqRem n₁ k (u₂ 0) - freqRem n₁ k (u₁ 0)
    let Δ₂ : ℝ := freqRem n₂ k (u₂ 1) - freqRem n₂ k (u₁ 1)
    have hΔ₁_abs : |Δ₁| < 1 / (k : ℝ) := by
      have hb₁ := freqRem_bounds n₁ hk1 (u₁ 0); have hb₂ := freqRem_bounds n₁ hk1 (u₂ 0)
      exact abs_lt.mpr ⟨by dsimp only [Δ₁]; linarith, by dsimp only [Δ₁]; linarith⟩
    have hΔ₂_abs : |Δ₂| < 1 / (k : ℝ) := by
      have hb₁ := freqRem_bounds n₂ hk1 (u₁ 1); have hb₂ := freqRem_bounds n₂ hk1 (u₂ 1)
      exact abs_lt.mpr ⟨by dsimp only [Δ₂]; linarith, by dsimp only [Δ₂]; linarith⟩
    have hw_eq : u₂ - u₁ = ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
        (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero]
        rw [← coe_torusRep (u₂ 0), ← coe_torusRep (u₁ 0), ← QuotientAddGroup.mk_sub,
          sub_torusRep_of_freqCell_eq n₁ hcell1]
      · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← coe_torusRep (u₂ 1), ← coe_torusRep (u₁ 1), ← QuotientAddGroup.mk_sub,
          sub_torusRep_of_freqCell_eq n₂ hcell2]
    have horth_u := hΛ_orth u₁ hu₁Λ u₂ hu₂Λ hne
    rw [finsum_blockLift_mFourier A k, hw_eq] at horth_u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at horth_u
    rw [sum_fourier_natCast_div_eq k d₁ Δ₁, sum_fourier_natCast_div_eq k d₂ Δ₂] at horth_u
    have hAsum0 : (∑ a ∈ A.toFinset, UnitAddTorus.mFourier (zmodPairRep a)
        ![(((d₁ : ℝ) + Δ₁) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
          (((d₂ : ℝ) + Δ₂) / (n₂ : ℝ) : AddCircle (1 : ℝ))]) = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp horth_u).resolve_right
        (geom_sum_fourier_ne_zero_of_abs_lt hk1 hΔ₂_abs))).resolve_right
        (geom_sum_fourier_ne_zero_of_abs_lt hk1 hΔ₁_abs))
    have hμ_diff : ((d₁ : ZMod n₁), (d₂ : ZMod n₂)) = μ u₂ - μ u₁ := by
      dsimp only [d₁, d₂, μ, freqMod]; ext <;> push_cast <;> rfl
    have hnorm := norm_fourierInd_le_of_sum_mFourier_eq_zero A hΔ₁_abs hΔ₂_abs hAsum0
    rw [hμ_diff] at hnorm
    exact hzero_of_lt _ (hnorm.trans_lt hbound_k)
  have hinj_μ : Set.InjOn μ (S₀ : Set (UnitAddTorus (Fin 2))) := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    have hz := hkey u₁ hu₁ u₂ hu₂ hne
    rw [heq, sub_self, fourierInd_zero] at hz
    exact (Nat.cast_ne_zero.mpr hM_pos.ne') hz
  rw [isSpectralFinite_iff_exists_isSpectrum2D]
  refine ⟨μ '' (S₀ : Set (UnitAddTorus (Fin 2))),
    isSpectrum2D_iff_ncard_and_fourierInd.mpr ⟨?_, ?_⟩⟩
  · rw [hinj_μ.ncard_image, Set.ncard_coe_finset, hS₀_card]
  · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne
    exact hkey u₁ hu₁ u₂ hu₂ fun hu ↦ hne (congrArg μ hu)

end SpectralTransference

/-! ### 3. Quantitative lattice tiling transference for block lifts -/

section TilingTransference

private def modZMod (n₁ n₂ : ℕ) : (Fin 2 → ℤ) →+ ZMod n₁ × ZMod n₂ where
  toFun z := ((z 0 : ZMod n₁), (z 1 : ZMod n₂))
  map_zero' := by simp
  map_add' z w := by ext <;> simp
private lemma modZMod_zmodPairRep {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (a : ZMod n₁ × ZMod n₂) : modZMod n₁ n₂ (zmodPairRep a) = a := by ext <;> simp [modZMod]
private lemma add_mul_int_inj_of_lt {k : ℕ} {j j' : ℕ} {r r' : ℤ} (hj : j < k) (hj' : j' < k)
    (heq : (j : ℤ) + (k : ℤ) * r = (j' : ℤ) + (k : ℤ) * r') : j = j' ∧ r = r' := by
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hmod := congrArg (· % (k : ℤ)) heq
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hmod
  obtain rfl : j = j' := Int.ofNat.inj hmod
  exact ⟨rfl, mul_left_cancel₀ hk_pos.ne' (add_left_cancel heq)⟩

/-- For nonzero moduli $n_1, n_2$ and $k \ge 1$, if $A$ tiles $\mathbb{Z}_{n_1} \times
\mathbb{Z}_{n_2}$ by translations, then `blockLift A k` tiles $\mathbb{Z}^2$. -/
theorem tilesZ2_blockLift_of_isGroupTile {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A : Set (ZMod n₁ × ZMod n₂)} (hA : IsGroupTile A) {k : ℕ} (hk : 1 ≤ k) :
    TilesZ2 (blockLift A k) := by
  obtain ⟨B, hAB⟩ := isGroupTile_iff.mp hA
  rw [tilesZ2_iff, isGroupTile_iff]
  let T : Set (Fin 2 → ℤ) :=
    {w | ∃ b ∈ B, ∃ r₁ r₂ : ℤ, w = zmodPairRep b + ![((k * n₁ : ℤ) * r₁), ((k * n₂ : ℤ) * r₂)]}
  refine ⟨T, isDirectSum_iff_add_eq_univ_and_unique.mpr ⟨Set.eq_univ_iff_forall.mpr fun z ↦ ?_,
    fun u₁ hu₁ u₂ hu₂ w₁ hw₁ w₂ hw₂ heq ↦ ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hAB.exists (modZMod n₁ n₂ z)
    have hd1 : ((n₁ : ℤ) ∣ z 0 - ((a.1.val : ℤ) + (b.1.val : ℤ))) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa [modZMod] using congrArg Prod.fst hab
    have hd2 : ((n₂ : ℤ) ∣ z 1 - ((a.2.val : ℤ) + (b.2.val : ℤ))) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa [modZMod] using congrArg Prod.snd hab
    obtain ⟨q₁, hq₁⟩ := hd1; obtain ⟨q₂, hq₂⟩ := hd2
    have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    let j₁ : ℕ := (q₁ % (k : ℤ)).toNat; let r₁ : ℤ := q₁ / (k : ℤ)
    let j₂ : ℕ := (q₂ % (k : ℤ)).toNat; let r₂ : ℤ := q₂ / (k : ℤ)
    have hj₁_coe : (j₁ : ℤ) = q₁ % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hk_pos.ne')
    have hj₂_coe : (j₂ : ℤ) = q₂ % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hk_pos.ne')
    have hj₁_lt : j₁ < k := by
      have hlt := Int.emod_lt_of_pos q₁ hk_pos; rw [← hj₁_coe] at hlt; exact_mod_cast hlt
    have hj₂_lt : j₂ < k := by
      have hlt := Int.emod_lt_of_pos q₂ hk_pos; rw [← hj₂_coe] at hlt; exact_mod_cast hlt
    have hqr₁ : (j₁ : ℤ) + (k : ℤ) * r₁ = q₁ := hj₁_coe ▸ Int.emod_add_mul_ediv q₁ (k : ℤ)
    have hqr₂ : (j₂ : ℤ) + (k : ℤ) * r₂ = q₂ := hj₂_coe ▸ Int.emod_add_mul_ediv q₂ (k : ℤ)
    refine Set.mem_add.mpr ⟨zmodPairRep a + ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)], ?_,
      zmodPairRep b + ![((k * n₁ : ℤ) * r₁), ((k * n₂ : ℤ) * r₂)], ⟨b, hb, r₁, r₂, rfl⟩, ?_⟩
    · rw [blockLift_def]
      exact Set.mem_add.mpr ⟨zmodPairRep a, ⟨a, ha, rfl⟩, _,
        mem_blockGrid_iff.mpr ⟨j₁, hj₁_lt, j₂, hj₂_lt, rfl⟩, rfl⟩
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, zmodPairRep_apply_zero,
          Matrix.cons_val_zero]
        linarith [congrArg (fun x : ℤ ↦ (n₁ : ℤ) * x) hqr₁]
      · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, zmodPairRep_apply_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [congrArg (fun x : ℤ ↦ (n₂ : ℤ) * x) hqr₂]
  · rw [blockLift_def] at hu₁ hu₂
    obtain ⟨_, ⟨a₁, ha₁, rfl⟩, _, hj₁_mem, rfl⟩ := Set.mem_add.mp hu₁
    obtain ⟨_, ⟨a₂, ha₂, rfl⟩, _, hj₂_mem, rfl⟩ := Set.mem_add.mp hu₂
    obtain ⟨j₁₁, hj₁₁, j₁₂, hj₁₂, rfl⟩ := mem_blockGrid_iff.mp hj₁_mem
    obtain ⟨j₂₁, hj₂₁, j₂₂, hj₂₂, rfl⟩ := mem_blockGrid_iff.mp hj₂_mem
    obtain ⟨b₁, hb₁, r₁₁, r₁₂, rfl⟩ := hw₁
    obtain ⟨b₂, hb₂, r₂₁, r₂₂, rfl⟩ := hw₂
    have hmod_eq : a₁ + b₁ = a₂ + b₂ := by
      have hm := congrArg (modZMod n₁ n₂) heq
      have hgrid0 : ∀ j : ℕ × ℕ, modZMod n₁ n₂ ![(n₁ * j.1 : ℤ), (n₂ * j.2 : ℤ)] = 0 :=
        fun _ ↦ by ext <;> simp [modZMod]
      have hlat0 : ∀ r : ℤ × ℤ,
          modZMod n₁ n₂ ![((k * n₁ : ℤ) * r.1), ((k * n₂ : ℤ) * r.2)] = 0 :=
        fun _ ↦ by ext <;> simp [modZMod, mul_assoc]
      simpa only [map_add, modZMod_zmodPairRep, hgrid0 (j₁₁, j₁₂), hgrid0 (j₂₁, j₂₂),
        hlat0 (r₁₁, r₁₂), hlat0 (r₂₁, r₂₂), add_zero] using hm
    obtain ⟨rfl, rfl⟩ := hAB.eq_of_add_eq ha₁ ha₂ hb₁ hb₂ hmod_eq
    have hc0 := congrFun heq 0; have hc1 := congrFun heq 1
    simp only [Pi.add_apply, zmodPairRep_apply_zero, zmodPairRep_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    have hn₁_ne : (n₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₁)
    have hn₂_ne : (n₂ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₂)
    have hlin1 : (j₁₁ : ℤ) + (k : ℤ) * r₁₁ = (j₂₁ : ℤ) + (k : ℤ) * r₂₁ :=
      mul_left_cancel₀ hn₁_ne (by linarith)
    have hlin2 : (j₁₂ : ℤ) + (k : ℤ) * r₁₂ = (j₂₂ : ℤ) + (k : ℤ) * r₂₂ :=
      mul_left_cancel₀ hn₂_ne (by linarith)
    obtain ⟨rfl, rfl⟩ := add_mul_int_inj_of_lt hj₁₁ hj₂₁ hlin1
    obtain ⟨rfl, rfl⟩ := add_mul_int_inj_of_lt hj₁₂ hj₂₂ hlin2
    exact ⟨rfl, rfl⟩

private def zBox (a₁ b₁ a₂ b₂ : ℤ) : Finset (Fin 2 → ℤ) :=
  (Finset.Ico a₁ b₁ ×ˢ Finset.Ico a₂ b₂).map
    ⟨fun p : ℤ × ℤ ↦ ![p.1, p.2], fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)⟩

private lemma mem_zBox {a₁ b₁ a₂ b₂ : ℤ} {v : Fin 2 → ℤ} :
    v ∈ zBox a₁ b₁ a₂ b₂ ↔ (a₁ ≤ v 0 ∧ v 0 < b₁) ∧ (a₂ ≤ v 1 ∧ v 1 < b₂) := by
  simp only [zBox, Finset.mem_map, Finset.mem_product, Finset.mem_Ico]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hx, hy⟩, hv⟩ ↦ hv ▸ ⟨hx, hy⟩,
    fun ⟨hx, hy⟩ ↦ ⟨(v 0, v 1), ⟨hx, hy⟩, by ext i; fin_cases i <;> rfl⟩⟩

private lemma card_zBox_of_eq {a₁ b₁ a₂ b₂ : ℤ} {w₁ w₂ : ℕ}
    (h₁ : b₁ - a₁ = (w₁ : ℤ)) (h₂ : b₂ - a₂ = (w₂ : ℤ)) :
    (zBox a₁ b₁ a₂ b₂).card = w₁ * w₂ := by
  rw [zBox, Finset.card_map, Finset.card_product, Int.card_Ico, Int.card_Ico, h₁, h₂,
    Int.toNat_natCast, Int.toNat_natCast]

private lemma mem_blockLift_iff_modZMod_and_mem_zBox {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (A : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) (v : Fin 2 → ℤ) :
    v ∈ blockLift A k ↔ modZMod n₁ n₂ v ∈ A ∧ v ∈ zBox 0 ((k : ℤ) * n₁) 0 ((k : ℤ) * n₂) := by
  constructor
  · intro hv; rw [blockLift_def] at hv
    obtain ⟨_, ⟨a, ha, rfl⟩, _, hj, rfl⟩ := Set.mem_add.mp hv
    obtain ⟨j₁, hj₁, j₂, hj₂, rfl⟩ := mem_blockGrid_iff.mp hj
    have hmod : modZMod n₁ n₂ (zmodPairRep a + ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)]) = a := by
      rw [map_add, modZMod_zmodPairRep]
      have h0 : modZMod n₁ n₂ ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)] = 0 := by ext <;> simp [modZMod]
      rw [h0, add_zero]
    rw [hmod, mem_zBox]
    have ha1 : (a.1.val : ℤ) < (n₁ : ℤ) := by exact_mod_cast a.1.val_lt
    have ha2 : (a.2.val : ℤ) < (n₂ : ℤ) := by exact_mod_cast a.2.val_lt
    have hj1' : (j₁ : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hj₁
    have hj2' : (j₂ : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hj₂
    refine ⟨ha, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Pi.add_apply, zmodPairRep_apply_zero, zmodPairRep_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · positivity
    · nlinarith
    · positivity
    · nlinarith
  · rintro ⟨ha, hv_box⟩
    obtain ⟨⟨hv0_nn, hv0_lt⟩, ⟨hv1_nn, hv1_lt⟩⟩ := mem_zBox.mp hv_box
    let m₁ : ℕ := (v 0).toNat; let m₂ : ℕ := (v 1).toNat
    have hm₁_coe : (m₁ : ℤ) = v 0 := Int.toNat_of_nonneg hv0_nn
    have hm₂_coe : (m₂ : ℤ) = v 1 := Int.toNat_of_nonneg hv1_nn
    have hm₁_lt : m₁ < k * n₁ := by rw [← hm₁_coe] at hv0_lt; exact_mod_cast hv0_lt
    have hm₂_lt : m₂ < k * n₂ := by rw [← hm₂_coe] at hv1_lt; exact_mod_cast hv1_lt
    let j₁ : ℕ := m₁ / n₁; let j₂ : ℕ := m₂ / n₂
    have hj₁_lt : j₁ < k := (Nat.div_lt_iff_lt_mul (NeZero.pos n₁)).mpr hm₁_lt
    have hj₂_lt : j₂ < k := (Nat.div_lt_iff_lt_mul (NeZero.pos n₂)).mpr hm₂_lt
    have hval1 : (modZMod n₁ n₂ v).1.val = m₁ % n₁ := by
      change (v 0 : ZMod n₁).val = m₁ % n₁; rw [← hm₁_coe, Int.cast_natCast, ZMod.val_natCast]
    have hval2 : (modZMod n₁ n₂ v).2.val = m₂ % n₂ := by
      change (v 1 : ZMod n₂).val = m₂ % n₂; rw [← hm₂_coe, Int.cast_natCast, ZMod.val_natCast]
    rw [blockLift_def]
    refine Set.mem_add.mpr ⟨zmodPairRep (modZMod n₁ n₂ v), ⟨_, ha, rfl⟩,
      ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)], mem_blockGrid_iff.mpr ⟨j₁, hj₁_lt, j₂, hj₂_lt, rfl⟩, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, zmodPairRep_apply_zero,
        Matrix.cons_val_zero, hval1, ← hm₁_coe]
      exact_mod_cast Nat.mod_add_div m₁ n₁
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, zmodPairRep_apply_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, hval2, ← hm₂_coe]
      exact_mod_cast Nat.mod_add_div m₂ n₂

private def outerRingBox (n₁ n₂ k : ℕ) : Finset (Fin 2 → ℤ) :=
  zBox (-(n₁ : ℤ)) (((k : ℤ) + 1) * n₁) (-(n₂ : ℤ)) (((k : ℤ) + 1) * n₂)

private def innerRingBox (n₁ n₂ k : ℕ) : Finset (Fin 2 → ℤ) :=
  zBox (n₁ : ℤ) (((k : ℤ) - 1) * n₁) (n₂ : ℤ) (((k : ℤ) - 1) * n₂)

private lemma card_sdiff_ringBox {n₁ n₂ k : ℕ} (hk3 : 3 ≤ k) :
    (outerRingBox n₁ n₂ k \ innerRingBox n₁ n₂ k).card = 8 * k * n₁ * n₂ := by
  have hinner_sub : innerRingBox n₁ n₂ k ⊆ outerRingBox n₁ n₂ k := by
    intro v hv
    obtain ⟨⟨hv0_lo, hv0_hi⟩, ⟨hv1_lo, hv1_hi⟩⟩ := mem_zBox.mp hv
    have hn1_nn : (0 : ℤ) ≤ (n₁ : ℤ) := Nat.cast_nonneg n₁
    have hn2_nn : (0 : ℤ) ≤ (n₂ : ℤ) := Nat.cast_nonneg n₂
    exact mem_zBox.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsum := Finset.card_sdiff_add_card_eq_card hinner_sub
  have houter : (outerRingBox n₁ n₂ k).card = ((k + 2) * n₁) * ((k + 2) * n₂) :=
    card_zBox_of_eq (by push_cast; ring) (by push_cast; ring)
  have hinner : (innerRingBox n₁ n₂ k).card = ((k - 2) * n₁) * ((k - 2) * n₂) := by
    have hk2 : 2 ≤ k := by omega
    exact card_zBox_of_eq
      (by rw [Nat.cast_mul, Nat.cast_sub hk2]; push_cast; ring)
      (by rw [Nat.cast_mul, Nat.cast_sub hk2]; push_cast; ring)
  rw [houter, hinner] at hsum
  have hk_eq : k = (k - 2) + 2 := by omega
  have halg : ((k + 2) * n₁) * ((k + 2) * n₂) =
      8 * k * n₁ * n₂ + ((k - 2) * n₁) * ((k - 2) * n₂) := by
    nth_rw 1 [hk_eq]; nth_rw 2 [hk_eq]; nth_rw 3 [hk_eq]; ring
  linarith

private lemma pad_sq_mul_lt (C P : ℕ) :
    (2 * C * P + C + 1 + C) * (2 * C * P + C + 1 + C) * P <
      (2 * C * P + C + 1) * (2 * C * P + C + 1) * (P + 1) := by
  set m := 2 * C * P + C + 1 with hm; have hm_pos : 1 ≤ m := by omega
  have hcp : (C * P) * C ≤ m * C :=
    Nat.mul_le_mul_right C (by have h := hm; rw [mul_assoc 2 C P] at h; omega)
  have hrhs : m * m * (P + 1) = m * m * P + 2 * m * C * P + m * C + m := by
    calc m * m * (P + 1) = m * m * P + m * (2 * C * P + C + 1) := by rw [← hm]; ring
      _ = m * m * P + 2 * m * C * P + m * C + m := by ring
  have hlhs : (m + C) * (m + C) * P = m * m * P + 2 * m * C * P + (C * P) * C := by ring
  omega

private lemma isGroupTile_of_window_inclusion {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A : Set (ZMod n₁ × ZMod n₂)} {k : ℕ} {T : Set (Fin 2 → ℤ)}
    (hTile : IsDirectSum (blockLift A k) T) (x : Fin 2 → ℤ)
    (hwindow : ∀ σ ∈ T, (∃ z, z - x ∈ zBox 0 n₁ 0 n₂ ∧ z - σ ∈ blockLift A k) →
      ∀ z, z - x ∈ zBox 0 n₁ 0 n₂ → z - σ ∈ zBox 0 ((k : ℤ) * n₁) 0 ((k : ℤ) * n₂)) :
    IsGroupTile A := by
  let P_x : Set (Fin 2 → ℤ) := {z | z - x ∈ zBox 0 n₁ 0 n₂}
  let I_x : Set (Fin 2 → ℤ) := {σ ∈ T | ∃ z ∈ P_x, z - σ ∈ blockLift A k}
  have htrunc : ∀ σ ∈ I_x, ∀ z ∈ P_x,
      z - σ ∈ blockLift A k ↔ modZMod n₁ n₂ z - modZMod n₁ n₂ σ ∈ A := fun σ hσ z hz ↦ by
    rw [mem_blockLift_iff_modZMod_and_mem_zBox, map_sub]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hwindow σ hσ.1 hσ.2 z hz⟩⟩
  let cellRep : ZMod n₁ × ZMod n₂ → (Fin 2 → ℤ) := fun g ↦
    x + zmodPairRep (g - modZMod n₁ n₂ x)
  have hcellRep_mem : ∀ g, cellRep g ∈ P_x := fun g ↦ by
    change (x + zmodPairRep (g - modZMod n₁ n₂ x)) - x ∈ zBox 0 n₁ 0 n₂
    rw [add_sub_cancel_left, mem_zBox]
    exact ⟨⟨zmodPairRep_nonneg _ 0, zmodPairRep_apply_zero_lt _⟩,
      ⟨zmodPairRep_nonneg _ 1, zmodPairRep_apply_one_lt _⟩⟩
  have hcellRep_mod : ∀ g, modZMod n₁ n₂ (cellRep g) = g := fun g ↦ by
    dsimp only [cellRep]; rw [map_add, modZMod_zmodPairRep, add_sub_cancel]
  rw [isGroupTile_iff]
  refine ⟨modZMod n₁ n₂ '' I_x, isDirectSum_iff_add_eq_univ_and_unique.mpr
    ⟨Set.eq_univ_iff_forall.mpr fun g ↦ ?_, fun a₁ _ a₂ _ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩⟩
  · obtain ⟨u, hu, σ, hσ, huσ⟩ := hTile.exists (cellRep g)
    have hσ_Ix : σ ∈ I_x := ⟨hσ, cellRep g, hcellRep_mem g, by
      rwa [show cellRep g - σ = u by rw [← huσ, add_sub_cancel_right]]⟩
    have ha : modZMod n₁ n₂ u ∈ A :=
      (mem_blockLift_iff_modZMod_and_mem_zBox A k u).mp hu |>.1
    refine Set.mem_add.mpr ⟨modZMod n₁ n₂ u, ha, modZMod n₁ n₂ σ, ⟨σ, hσ_Ix, rfl⟩, ?_⟩
    rw [← map_add, huσ, hcellRep_mod]
  · obtain ⟨σ₁, hσ₁, rfl⟩ := hb₁; obtain ⟨σ₂, hσ₂, rfl⟩ := hb₂
    let g := a₁ + modZMod n₁ n₂ σ₁
    have hz1 : cellRep g - σ₁ ∈ blockLift A k := by
      rw [htrunc σ₁ hσ₁ (cellRep g) (hcellRep_mem g), hcellRep_mod]
      dsimp only [g]; rwa [add_sub_cancel_right]
    have hz2 : cellRep g - σ₂ ∈ blockLift A k := by
      rw [htrunc σ₂ hσ₂ (cellRep g) (hcellRep_mem g), hcellRep_mod]
      dsimp only [g]; rwa [heq, add_sub_cancel_right]
    obtain ⟨_, rfl⟩ := hTile.eq_of_add_eq hz1 hz2 hσ₁.1 hσ₂.1 (by simp)
    exact ⟨add_right_cancel heq, rfl⟩

/-- For nonzero moduli $n_1, n_2$, if a nonempty subset $A \subseteq \mathbb{Z}_{n_1} \times
\mathbb{Z}_{n_2}$ does not tile $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$, then `blockLift A k`
does not tile $\mathbb{Z}^2$ whenever $k > \max\{2, 8 n_1 n_2 / |A|\}$. -/
theorem not_tilesZ2_blockLift_of_not_isGroupTile {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A : Set (ZMod n₁ × ZMod n₂)} (hAne : A.Nonempty) (hA : ¬ IsGroupTile A) {k : ℕ}
    (hk : max (2 : ℝ) ((8 * (n₁ : ℝ) * (n₂ : ℝ)) / (A.ncard : ℝ)) < (k : ℝ)) :
    ¬ TilesZ2 (blockLift A k) := by
  classical
  intro hTiles
  obtain ⟨T, hTile⟩ := isGroupTile_iff.mp (tilesZ2_iff.mp hTiles)
  have hM_pos : 0 < A.ncard := (Set.ncard_pos A.toFinite).mpr hAne
  have hk_gt2 : 2 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have hk3 : 3 ≤ k := by omega
  have h8_lt : 8 * n₁ * n₂ < A.ncard * k := by
    have hreal : (8 * (n₁ : ℝ) * (n₂ : ℝ)) / (A.ncard : ℝ) < (k : ℝ) :=
      (le_max_right _ _).trans_lt hk
    have hM_rpos : (0 : ℝ) < (A.ncard : ℝ) := by exact_mod_cast hM_pos
    have hmul := (div_lt_iff₀ hM_rpos).mp hreal
    rw [mul_comm (k : ℝ)] at hmul; exact_mod_cast hmul
  let P_coeff : ℕ := 8 * k * n₁ * n₂
  let Q_coeff : ℕ := A.ncard * k ^ 2
  have hPQ : P_coeff + 1 ≤ Q_coeff := Nat.succ_le_of_lt <| by
    calc 8 * k * n₁ * n₂ = (8 * n₁ * n₂) * k := by ring
      _ < (A.ncard * k) * k := Nat.mul_lt_mul_of_pos_right h8_lt (by omega)
      _ = A.ncard * k ^ 2 := by ring
  let C_pad : ℕ := n₁ + n₂ + 2 * k * n₁ + 2 * k * n₂
  let m_side : ℕ := 2 * C_pad * P_coeff + C_pad + 1
  let N : ℕ := m_side + n₁ + n₂
  let C_N : Finset (Fin 2 → ℤ) := zBox 0 N 0 N
  let D_N : Finset (Fin 2 → ℤ) := zBox 0 ((N - n₁ : ℕ) : ℤ) 0 ((N - n₂ : ℕ) : ℤ)
  let T_N : Finset (Fin 2 → ℤ) :=
    (zBox (-((k : ℤ) * n₁)) N (-((k : ℤ) * n₂)) N).filter fun σ ↦
      σ ∈ T ∧ ∃ u ∈ blockLift A k, σ + u ∈ C_N
  have h_mem_T_N : ∀ σ ∈ T, (∃ u ∈ blockLift A k, σ + u ∈ C_N) → σ ∈ T_N := by
    intro σ hσ ⟨u, hu, hσu⟩
    obtain ⟨⟨hu0_nn, hu0_lt⟩, ⟨hu1_nn, hu1_lt⟩⟩ :=
      mem_zBox.mp ((mem_blockLift_iff_modZMod_and_mem_zBox A k u).mp hu).2
    obtain ⟨⟨hc0_nn, hc0_lt⟩, ⟨hc1_nn, hc1_lt⟩⟩ := mem_zBox.mp hσu
    simp only [Pi.add_apply] at hc0_nn hc0_lt hc1_nn hc1_lt
    exact Finset.mem_filter.mpr
      ⟨mem_zBox.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hσ, u, hu, hσu⟩
  let A_fin : Finset (Fin 2 → ℤ) := (finite_blockLift A k).toFinset
  have hT_count : T_N.card * Q_coeff ≤ (N + 2 * k * n₁) * (N + 2 * k * n₂) := by
    let tileUnion : Finset (Fin 2 → ℤ) :=
      T_N.biUnion fun σ ↦ A_fin.map ⟨fun u ↦ σ + u, add_right_injective σ⟩
    let bigBox_N : Finset (Fin 2 → ℤ) :=
      zBox (-((k : ℤ) * n₁)) ((N : ℤ) + (k : ℤ) * n₁) (-((k : ℤ) * n₂)) ((N : ℤ) + (k : ℤ) * n₂)
    have hsub : tileUnion ⊆ bigBox_N := by
      intro z hz
      obtain ⟨σ, hσN, hz_map⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨u, hu_fin, rfl⟩ := Finset.mem_map.mp hz_map
      obtain ⟨⟨hσ0_lo, hσ0_hi⟩, ⟨hσ1_lo, hσ1_hi⟩⟩ := mem_zBox.mp (Finset.mem_filter.mp hσN).1
      obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩⟩ := mem_zBox.mp
        ((mem_blockLift_iff_modZMod_and_mem_zBox A k u).mp
          ((finite_blockLift A k).mem_toFinset.mp hu_fin)).2
      refine mem_zBox.mpr ?_; simp only [Function.Embedding.coeFn_mk, Pi.add_apply]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdisj : (T_N : Set (Fin 2 → ℤ)).PairwiseDisjoint
        (fun σ ↦ A_fin.map ⟨fun u ↦ σ + u, add_right_injective σ⟩) := by
      intro σ₁ hσ₁ σ₂ hσ₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_map.mp hz₂
      have huniq := hTile.eq_of_add_eq ((finite_blockLift A k).mem_toFinset.mp hu₂)
        ((finite_blockLift A k).mem_toFinset.mp hu₁)
        (Finset.mem_filter.mp hσ₂).2.1 (Finset.mem_filter.mp hσ₁).2.1
        (by simpa [add_comm] using heq)
      exact hne huniq.2.symm
    have hcard_eq : tileUnion.card = T_N.card * Q_coeff := by
      rw [Finset.card_biUnion hdisj]
      have hA_card : A_fin.card = Q_coeff := by
        rw [← Set.ncard_eq_toFinset_card _ (finite_blockLift A k), ncard_blockLift]
      simp_rw [Finset.card_map, hA_card, Finset.sum_const, smul_eq_mul]
    have hbig : bigBox_N.card = (N + 2 * k * n₁) * (N + 2 * k * n₂) :=
      card_zBox_of_eq (by push_cast; ring) (by push_cast; ring)
    rw [← hcard_eq, ← hbig]; exact Finset.card_le_card hsub
  let ring_k : Finset (Fin 2 → ℤ) := outerRingBox n₁ n₂ k \ innerRingBox n₁ n₂ k
  let ringUnion : Finset (Fin 2 → ℤ) :=
    T_N.biUnion fun σ ↦ ring_k.map ⟨fun r ↦ σ + r, add_right_injective σ⟩
  have hring_lt_D : ringUnion.card < D_N.card := by
    have hringUnion_le : ringUnion.card ≤ T_N.card * P_coeff :=
      Finset.card_biUnion_le.trans (by
        dsimp only [ring_k]
        simp_rw [Finset.card_map, card_sdiff_ringBox hk3, Finset.sum_const, smul_eq_mul]
        exact le_rfl)
    have hD_card : D_N.card = (N - n₁) * (N - n₂) := card_zBox_of_eq (by simp) (by simp)
    have hprod_lt : ringUnion.card * Q_coeff < D_N.card * Q_coeff := by
      have h2 : (N + 2 * k * n₁) * (N + 2 * k * n₂) ≤ (m_side + C_pad) * (m_side + C_pad) :=
        Nat.mul_le_mul (by dsimp only [N, C_pad]; linarith [Nat.zero_le (2 * k * n₂)])
          (by dsimp only [N, C_pad]; linarith [Nat.zero_le (2 * k * n₁)])
      have h3 : m_side * m_side ≤ D_N.card := by
        rw [hD_card]
        exact Nat.mul_le_mul
          (Nat.le_sub_of_add_le (by dsimp only [N]; linarith [Nat.zero_le n₂]))
          (Nat.le_sub_of_add_le (by dsimp only [N]; linarith [Nat.zero_le n₁]))
      calc ringUnion.card * Q_coeff
          ≤ (T_N.card * P_coeff) * Q_coeff := Nat.mul_le_mul_right _ hringUnion_le
        _ = (T_N.card * Q_coeff) * P_coeff := by ring
        _ ≤ (N + 2 * k * n₁) * (N + 2 * k * n₂) * P_coeff := Nat.mul_le_mul_right _ hT_count
        _ ≤ (m_side + C_pad) * (m_side + C_pad) * P_coeff := Nat.mul_le_mul_right _ h2
        _ < m_side * m_side * (P_coeff + 1) := pad_sq_mul_lt C_pad P_coeff
        _ ≤ m_side * m_side * Q_coeff := Nat.mul_le_mul_left _ hPQ
        _ ≤ D_N.card * Q_coeff := Nat.mul_le_mul_right _ h3
    exact lt_of_mul_lt_mul_right' hprod_lt
  have hex_x : (D_N \ ringUnion).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact not_le_of_gt hring_lt_D (Finset.card_le_card hempty)
  obtain ⟨x, hx_sdiff⟩ := hex_x
  obtain ⟨hx_D, hx_not_ring⟩ := Finset.mem_sdiff.mp hx_sdiff
  apply hA
  refine isGroupTile_of_window_inclusion hTile x fun σ hσ ⟨z₀, hz₀_Px, hz₀_A⟩ z hz_Px ↦ ?_
  obtain ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ := mem_zBox.mp hx_D
  obtain ⟨⟨hz00_lo, hz00_hi⟩, ⟨hz01_lo, hz01_hi⟩⟩ := mem_zBox.mp hz₀_Px
  simp only [Pi.sub_apply] at hz00_lo hz00_hi hz01_lo hz01_hi
  have hz₀_CN : σ + (z₀ - σ) ∈ C_N := by
    rw [add_sub_cancel]
    have hN1 : ((N - n₁ : ℕ) : ℤ) + (n₁ : ℤ) = (N : ℤ) := by
      rw [Nat.cast_sub (by dsimp only [N]; linarith [Nat.zero_le (m_side + n₂)] : n₁ ≤ N)]; ring
    have hN2 : ((N - n₂ : ℕ) : ℤ) + (n₂ : ℤ) = (N : ℤ) := by
      rw [Nat.cast_sub (by dsimp only [N]; linarith [Nat.zero_le (m_side + n₁)] : n₂ ≤ N)]; ring
    exact mem_zBox.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hσN : σ ∈ T_N := h_mem_T_N σ hσ ⟨z₀ - σ, hz₀_A, hz₀_CN⟩
  obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩⟩ :=
    mem_zBox.mp ((mem_blockLift_iff_modZMod_and_mem_zBox A k (z₀ - σ)).mp hz₀_A).2
  simp only [Pi.sub_apply] at hu0_lo hu0_hi hu1_lo hu1_hi
  have hx_outer : x - σ ∈ outerRingBox n₁ n₂ k := by
    have hn1_nn : (0 : ℤ) ≤ (n₁ : ℤ) := Nat.cast_nonneg n₁
    have hn2_nn : (0 : ℤ) ≤ (n₂ : ℤ) := Nat.cast_nonneg n₂
    rw [outerRingBox, mem_zBox]; simp only [Pi.sub_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hx_inner : x - σ ∈ innerRingBox n₁ n₂ k := by
    by_contra hni
    exact hx_not_ring (Finset.mem_biUnion.mpr ⟨σ, hσN,
      Finset.mem_map.mpr ⟨x - σ, Finset.mem_sdiff.mpr ⟨hx_outer, hni⟩, add_sub_cancel σ x⟩⟩)
  obtain ⟨⟨hxi0_lo, hxi0_hi⟩, ⟨hxi1_lo, hxi1_hi⟩⟩ := mem_zBox.mp hx_inner
  obtain ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩⟩ := mem_zBox.mp hz_Px
  simp only [Pi.sub_apply] at hxi0_lo hxi0_hi hxi1_lo hxi1_hi hz0_lo hz0_hi hz1_lo hz1_hi
  rw [mem_zBox]; simp only [Pi.sub_apply]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end TilingTransference

end Papers.arxiv_2607_15632
