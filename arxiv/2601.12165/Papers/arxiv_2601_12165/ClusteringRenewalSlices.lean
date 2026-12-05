module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ClusteringConditioning

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First/Last Renewal Slice Decompositions and Universal Word Constants

Renewal-slice `⊙` factorization lemmas and universal word-norm constants supporting Proposition 4.6
(`TruncatedClustering.lean`) and Theorem 1.6 (`ExponentialClustering.lean`):
- `one_le_norm_cylWavefn`: uniform norm lower bound `1 ≤ ‖Ψ_{b,N}‖`.
- `wordNormConst_mono`, `obsWordConst`: symmetric `(q, γ)`-independent word-norm constant.
- `firstRen_spec`, `lastRen_spec`, `firstRen_slice_eq_odot`, `lastRen_slice_eq_odot`,
  `bothRen_slice_eq_odot`, `fA_eq_zero_of_desert`: first/last renewal conditioning slices on
  `Ψ_{b,N}^{(AB)}` (`FQHS_as_MPS_Arxiv.tex`, lines 1860--1895 and 1997--2007).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Wavefunction Norm Lower Bound and Symmetric Word Constant -/

section ConstantsAndNormPos

/-- Every cylinder model wavefunction `Ψ_{b,N}` (`1 ≤ q`) has norm at least `1`. -/
theorem one_le_norm_cylWavefn {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) :
    1 ≤ ‖cylWavefn q γ b‖ := by
  nlinarith [one_le_norm_sq_cylWavefn hq γ b, norm_nonneg (cylWavefn q γ b)]

/-- Monotonicity of `wordNormConst` in both word lengths. -/
theorem wordNormConst_mono {kx₁ kx₂ ky₁ ky₂ : ℕ} (hx : kx₁ ≤ kx₂) (hy : ky₁ ≤ ky₂) :
    wordNormConst kx₁ ky₁ ≤ wordNormConst kx₂ ky₂ := by
  rw [wordNormConst_def, wordNormConst_def]
  refine Real.sqrt_le_sqrt ?_
  have hm : kx₁ + ky₁ ≤ kx₂ + ky₂ := add_le_add hx hy
  have hmR : ((kx₁ + ky₁ : ℕ) : ℝ) ≤ ((kx₂ + ky₂ : ℕ) : ℝ) := by exact_mod_cast hm
  have hxR : (kx₁ : ℝ) ≤ (kx₂ : ℝ) := by exact_mod_cast hx
  have hp1 : (kx₁ + 1 : ℝ) ^ kx₁ ≤ (kx₂ + 1 : ℝ) ^ kx₂ :=
    (pow_le_pow_left₀ (by positivity) (by linarith) kx₁).trans
      (pow_le_pow_right₀ (by linarith) hx)
  have hp2 : (2 : ℝ) ^ (kx₁ + ky₁) ≤ (2 : ℝ) ^ (kx₂ + ky₂) :=
    pow_le_pow_right₀ (by norm_num) hm
  have hp3 : (2 * (2 * ((kx₁ + ky₁ : ℕ) : ℝ) + 1)) ^ (2 * (kx₁ + ky₁) + 1) ≤
      (2 * (2 * ((kx₂ + ky₂ : ℕ) : ℝ) + 1)) ^ (2 * (kx₂ + ky₂) + 1) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h12 : (kx₁ + 1 : ℝ) ^ kx₁ * 2 ^ (kx₁ + ky₁) ≤
      (kx₂ + 1 : ℝ) ^ kx₂ * 2 ^ (kx₂ + ky₂) :=
    mul_le_mul hp1 hp2 (by positivity) (by positivity)
  have h34 : (((kx₁ + ky₁ : ℕ) + 1 : ℝ) *
        (9 * (2 * (2 * ((kx₁ + ky₁ : ℕ) : ℝ) + 1)) ^ (2 * (kx₁ + ky₁) + 1))) ≤
      (((kx₂ + ky₂ : ℕ) + 1 : ℝ) *
        (9 * (2 * (2 * ((kx₂ + ky₂ : ℕ) : ℝ) + 1)) ^ (2 * (kx₂ + ky₂) + 1))) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hp3 (by norm_num))
      (by positivity) (by positivity)
  have hprod := mul_le_mul h12 h34 (by positivity) (by positivity)
  linarith

/-- Symmetric universal word-norm constant `obsWordConst w := wordNormConst w w` depending only on
total word length `w = |X| + |Y|` (and independent of `q`, `γ`, `N`, `b`). -/
@[expose] def obsWordConst (w : ℕ) : ℝ := wordNormConst w w

/-- Positivity of `obsWordConst w`. -/
theorem obsWordConst_pos (w : ℕ) : 0 < obsWordConst w := wordNormConst_pos w w

/-- Lower bound `1 ≤ obsWordConst w`. -/
theorem one_le_obsWordConst (w : ℕ) : 1 ≤ obsWordConst w := one_le_wordNormConst w w

/-- Comparison `wordNormConst kx ky ≤ obsWordConst w` when `kx + ky ≤ w`. -/
theorem wordNormConst_le_obsWordConst {kx ky w : ℕ} (h : kx + ky ≤ w) :
    wordNormConst kx ky ≤ obsWordConst w :=
  wordNormConst_mono (by omega) (by omega)

end ConstantsAndNormPos

/-! ### 2. First/Last Renewal Locators and Slice `⊙` Decompositions -/

section RenewalSlices

/-- Specification of the first renewal boundary strictly above `kA` in `seg`. -/
theorem firstRen_spec {N kA : ℕ} (hkA : kA < N) (seg : Segmentation N) :
    let n := (seg.locateMonomer hkA).1.M₁ + (seg.locateMonomer hkA).1.M₂
    kA < n ∧ n ≤ N ∧ seg.hasBoundaryAt n ∧ ∀ r ∈ Finset.Ioo kA n, ¬ seg.hasBoundaryAt r := by
  intro n
  obtain ⟨sp, hsp⟩ : ∃ x, x = (seg.locateMonomer hkA).1 := ⟨_, rfl⟩
  have hto : sp.toSeg = seg := hsp ▸ (seg.locateMonomer hkA).2
  have hn_eq : n = sp.M₁ + sp.M₂ := by dsimp only [n]; rw [← hsp]
  have hs_sum : sp.M₁ + sp.M₂ + sp.M₃ = N := sp.sum_eq
  have hs_idx : kA < sp.M₁ + sp.M₂ := sp.idx_lt
  have hs_le : sp.M₁ ≤ kA := sp.le_idx
  have hn_gt : kA < n := by omega
  have hn_le : n ≤ N := by omega
  have hb_n : seg.hasBoundaryAt n := by
    rw [← hto, hn_eq]
    exact ⟨by omega, sp.leftSeg.append (Segmentation.single sp.M₂ sp.M₂_pos),
      sp.rightSeg.cast (by omega),
      by simp [MonomerSplit.parts_toSeg, List.append_assoc]⟩
  refine ⟨hn_gt, hn_le, hb_n, fun r hr hbr ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioo.mp hr
  have hsplit_seg : seg =
      ((sp.leftSeg.append (Segmentation.single sp.M₂ sp.M₂_pos)).append sp.rightSeg).cast
        hs_sum := by
    rw [← hto]; exact Segmentation.ext (by simp [MonomerSplit.parts_toSeg, List.append_assoc])
  rw [hsplit_seg, Segmentation.hasBoundaryAt_cast,
    Segmentation.hasBoundaryAt_append_le _ _ (by omega),
    Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)] at hbr
  exact Segmentation.not_hasBoundaryAt_single sp.M₂_pos (by omega) (by omega) hbr

/-- Uniqueness characterization of the first renewal boundary strictly above `kA`. -/
theorem firstRen_eq_of_boundary {N kA n : ℕ} (hkA : kA < N) {seg : Segmentation N}
    (hn1 : kA < n) (hbn : seg.hasBoundaryAt n)
    (hno : ∀ r ∈ Finset.Ioo kA n, ¬ seg.hasBoundaryAt r) :
    (seg.locateMonomer hkA).1.M₁ + (seg.locateMonomer hkA).1.M₂ = n := by
  obtain ⟨hf_gt, _, hfb, hfno⟩ := firstRen_spec hkA seg
  set f := (seg.locateMonomer hkA).1.M₁ + (seg.locateMonomer hkA).1.M₂
  rcases lt_trichotomy f n with hlt | heq | hgt
  · exact absurd hfb (hno f (Finset.mem_Ioo.mpr ⟨hf_gt, hlt⟩))
  · exact heq
  · exact absurd hbn (hfno n (Finset.mem_Ioo.mpr ⟨hn1, hgt⟩))

/-- Specification of the last renewal boundary at or below `kB` in `seg`. -/
theorem lastRen_spec {N kB : ℕ} (hkB : kB < N) (seg : Segmentation N) :
    let m := (seg.locateMonomer hkB).1.M₁
    m ≤ kB ∧ seg.hasBoundaryAt m ∧ ∀ r ∈ Finset.Ioc m kB, ¬ seg.hasBoundaryAt r := by
  intro m
  obtain ⟨sp, hsp⟩ : ∃ x, x = (seg.locateMonomer hkB).1 := ⟨_, rfl⟩
  have hto : sp.toSeg = seg := hsp ▸ (seg.locateMonomer hkB).2
  have hm_eq : m = sp.M₁ := by dsimp only [m]; rw [← hsp]
  have hs_sum : sp.M₁ + sp.M₂ + sp.M₃ = N := sp.sum_eq
  have hs_idx : kB < sp.M₁ + sp.M₂ := sp.idx_lt
  have hs_le : sp.M₁ ≤ kB := sp.le_idx
  have hm_le : m ≤ kB := by omega
  have hb_m : seg.hasBoundaryAt m := by
    rw [← hto, hm_eq]
    exact ⟨by omega, sp.leftSeg,
      ((Segmentation.single sp.M₂ sp.M₂_pos).append sp.rightSeg).cast (by omega),
      by simp [MonomerSplit.parts_toSeg, List.append_assoc]⟩
  refine ⟨hm_le, hb_m, fun r hr hbr ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
  have hsplit_seg : seg =
      (sp.leftSeg.append ((Segmentation.single sp.M₂ sp.M₂_pos).append sp.rightSeg)).cast
        (by omega) := by
    rw [← hto]; exact Segmentation.ext (by simp [MonomerSplit.parts_toSeg, List.append_assoc])
  rw [hsplit_seg, Segmentation.hasBoundaryAt_cast,
    Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega),
    Segmentation.hasBoundaryAt_append_le _ _ (by omega)] at hbr
  exact Segmentation.not_hasBoundaryAt_single sp.M₂_pos (by omega) (by omega) hbr

/-- Uniqueness characterization of the last renewal boundary at or below `kB`. -/
theorem lastRen_eq_of_boundary {N kB m : ℕ} (hkB : kB < N) {seg : Segmentation N}
    (hm2 : m ≤ kB) (hbm : seg.hasBoundaryAt m)
    (hno : ∀ r ∈ Finset.Ioc m kB, ¬ seg.hasBoundaryAt r) :
    (seg.locateMonomer hkB).1.M₁ = m := by
  obtain ⟨hl_le, hlb, hlno⟩ := lastRen_spec hkB seg
  set f := (seg.locateMonomer hkB).1.M₁
  rcases lt_trichotomy f m with hlt | heq | hgt
  · exact absurd hbm (hlno m (Finset.mem_Ioc.mpr ⟨hlt, hm2⟩))
  · exact heq
  · exact absurd hlb (hno f (Finset.mem_Ioc.mpr ⟨hgt, hl_le⟩))

/-- `⊙`-factorization of `cylSegWavefn` on `voidSegment b u v` across a boundary `a`. -/
theorem cylSegWavefn_voidSegment_append {q N u a v : ℕ} (hq : 1 ≤ q) (hua : u ≤ a)
    (hav : a ≤ v) (hv : v ≤ N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N)
    (s₁ : Segmentation (a - u)) (s₂ : Segmentation (v - a)) :
    cylSegWavefn q γ (voidSegment b u v hv) ((s₁.append s₂).cast (by omega)) =
      cylSectorCast q γ (by omega : (a - u) + (v - a) = v - u)
        (cylOdot q γ (voidSegment b u a (hav.trans hv))
          (cylSegWavefn q γ (voidSegment b u a (hav.trans hv)) s₁)
          (cylSegWavefn q γ (voidSegment b a v hv) s₂)) := by
  have hb := bConcat_voidSegment_mid b hua hav hv
  rw [← cylSegWavefn_append hq γ (voidSegment b u a (hav.trans hv)) (voidSegment b a v hv) s₁ s₂,
    cylSegWavefn_cast_eq, hb]

/-- The orbital shift associated to `voidSegment b 0 k` equals `elemBound q b k`. -/
theorem shift_voidSegment_zero_eq_elemBound (q : ℕ) {N k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) (b : OrdPartition N) :
    q * (k - 0) + (voidSegment b 0 k hkN).lastVal = elemBound q b k := by
  rw [(voidSegment b 0 k hkN).lastVal_of_pos (by omega), elemBound_of_pos_le q b hk1 hkN]
  simp [voidSegment_apply]

/-- Active orbitals of any sum of `cylSegWavefn` states lie strictly below `q * M + b₀.lastVal`. -/
theorem sum_segWavefn_orbital_lt {q M : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₀ : OrdPartition M) {ι : Type*} (S : Finset ι) (f : ι → Segmentation M)
    (mu : SectorPart q M)
    (hne : ⟪cylSectorOrbital q γ M mu, ∑ x ∈ S, cylSegWavefn q γ b₀ (f x)⟫_ℂ ≠ 0) :
    ∀ i : Fin M, mu.1 i < q * M + b₀.lastVal := by
  rw [inner_sum] at hne
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact cylSegWavefn_orbital_lt hq γ b₀ (f x) mu hx

/-- Diagonal reduction of `<∑ v_x, E (∑ v_y)>` when all off-diagonal matrix elements vanish. -/
theorem inner_sum_eq_diag_of_offDiag_zero {q N : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (E : Module.End ℂ (CylFockCore q γ)) {α : Type*}
    (R : Finset α) (v : α → CylSectorSpace q γ N)
    (hoff : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ⟪(coreOfSector q γ N (v x) : CylFockSpace q γ),
        (E (coreOfSector q γ N (v y)) : CylFockSpace q γ)⟫_ℂ = 0) :
    ⟪(coreOfSector q γ N (∑ x ∈ R, v x) : CylFockSpace q γ),
      (E (coreOfSector q γ N (∑ x ∈ R, v x)) : CylFockSpace q γ)⟫_ℂ =
      ∑ x ∈ R, ⟪(coreOfSector q γ N (v x) : CylFockSpace q γ),
        (E (coreOfSector q γ N (v x)) : CylFockSpace q γ)⟫_ℂ := by
  let emb : CylFockCore q γ →ₗ[ℂ] CylFockSpace q γ := Submodule.subtype _
  have hemb : ∀ z : CylFockCore q γ, (z : CylFockSpace q γ) = emb z := fun _ ↦ rfl
  rw [hemb, hemb, map_sum, map_sum, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [inner_sum]
  refine (Finset.sum_eq_single x (fun y hy hyx ↦ ?_) (fun hnot ↦ absurd hx hnot)).trans rfl
  exact hoff x hx y hy hyx.symm

private lemma cylSegWavefn_cast_sub_zero (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (s : Segmentation (N - 0)) :
    cylSegWavefn q γ b (s.cast (Nat.sub_zero N)) =
      cylSectorCast q γ (Nat.sub_zero N) (cylSegWavefn q γ (voidSegment b 0 N le_rfl) s) := by
  have hb0 : (voidSegment b 0 N le_rfl).cast (Nat.sub_zero N) = b := by
    ext i; simp [voidSegment_apply]
  rw [cylSegWavefn_cast_eq, hb0]

private lemma isTruncSeg_cast_sub_zero {q N l : ℕ} (b : OrdPartition N) {A B : LocalObs}
    {sN0 : Segmentation (N - 0)}
    (htr0 : isTruncSeg q (voidSegment b 0 N le_rfl)
      (subMonomerSet (truncIntervalAB q b A B) 0 N) l sN0) :
    isTruncSeg q b (truncIntervalAB q b A B) l (sN0.cast (Nat.sub_zero N)) := fun x hxI ↦ by
  have hb0 : (voidSegment b 0 N le_rfl).cast (Nat.sub_zero N) = b := by
    ext i; simp [voidSegment_apply]
  have h := htr0 x (mem_subMonomerSet_iff.mpr
    ⟨by have := (Finset.mem_filter.mp hxI).2; omega, by simpa using hxI⟩)
  rw [← hb0]; revert h
  generalize voidSegment b 0 N le_rfl = p0
  intro h
  have hc : ∀ {M K : ℕ} (hMK : M = K) (q0 : OrdPartition M) (t : Segmentation M),
      monomerActiveLen q (q0.cast hMK) (t.cast hMK) x = monomerActiveLen q q0 t x := by
    rintro M K rfl q0 t
    have hq0 : q0.cast rfl = q0 := by ext; rfl
    rw [hq0]; rfl
  rwa [hc]

/-- First-renewal slice `⊙` factorization on `[0, N)` (`kA < n ≤ N`, `0 < l`). -/
theorem firstRen_slice_eq_odot {q N kA n : ℕ} (hq : 1 ≤ q) (hkA_lt : kA < N)
    (hn_gt : kA < n) (hnN : n ≤ N) {A B : LocalObs} (hl : 0 < obsDist A B / 3)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    let I := truncIntervalAB q b A B
    let l := obsDist A B / 3
    let F_first := (Finset.univ.filter (isTruncSeg q (voidSegment b 0 n hnN)
        (subMonomerSet I 0 n) l)).filter
      (fun s₁ : Segmentation (n - 0) ↦ ∀ r ∈ Finset.Ioo kA n, ¬ s₁.hasBoundaryAt r)
    ∑ seg ∈ (Finset.univ.filter (isTruncSeg q b I l)).filter
        (fun s : Segmentation N ↦
          (s.locateMonomer hkA_lt).1.M₁ + (s.locateMonomer hkA_lt).1.M₂ = n),
        cylSegWavefn q γ b seg =
      cylSectorCast q γ (by omega : (n - 0) + (N - n) = N)
        (cylOdot q γ (voidSegment b 0 n hnN)
          (∑ s₁ ∈ F_first, cylSegWavefn q γ (voidSegment b 0 n hnN) s₁)
          (cylBlockWavefnAB q γ b A B n N le_rfl)) := by
  intro I l F_first
  rw [cylBlockWavefnAB_def, cylTruncWavefn_def, clm_sum_apply₂, map_sum]
  simp_rw [map_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p _ ↦ (p.1.append p.2).cast (by omega))
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨ht1, hno1⟩ := Finset.mem_filter.mp hp1
      have ht1' := (Finset.mem_filter.mp ht1).2
      have ht2' := (Finset.mem_filter.mp hp2).2
      let sN0 : Segmentation (N - 0) := (p.1.append p.2).cast (by omega)
      have htr0 : isTruncSeg q (voidSegment b 0 N le_rfl) (subMonomerSet I 0 N) l sN0 :=
        (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le n) hnN le_rfl b I p.1 p.2).mpr
          ⟨ht1', ht2'⟩
      have htr : isTruncSeg q b I l (sN0.cast (Nat.sub_zero N)) := isTruncSeg_cast_sub_zero b htr0
      have hbn : ((p.1.append p.2).cast (by omega) : Segmentation N).hasBoundaryAt n := by
        rw [Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_self] using p.2.hasBoundaryAt_zero
      have hno : ∀ r ∈ Finset.Ioo kA n,
          ¬ ((p.1.append p.2).cast (by omega) : Segmentation N).hasBoundaryAt r := by
        intro r hr
        rw [Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (by have := (Finset.mem_Ioo.mp hr).2; omega)]
        exact hno1 r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩,
        firstRen_eq_of_boundary hkA_lt hn_gt hbn hno⟩)
    (fun p₁ _ p₂ _ h ↦ Segmentation.append_injective
      (Segmentation.ext (by simpa using congrArg Segmentation.parts h)))
    (fun seg hseg ↦ by
      obtain ⟨htr_f, hfr⟩ := Finset.mem_filter.mp hseg
      have htr := (Finset.mem_filter.mp htr_f).2
      obtain ⟨_, _, hbn, hno⟩ := firstRen_spec hkA_lt seg
      rw [hfr] at hbn hno
      obtain ⟨_, s₁, s₂, hparts⟩ := hbn
      let s₁' : Segmentation (n - 0) := s₁.cast (Nat.sub_zero n).symm
      have hseg_eq : (s₁'.append s₂).cast (by omega) = seg :=
        Segmentation.ext (by simpa [s₁'] using hparts.symm)
      have htr_cat := (isTruncSeg_append_iff q hl hnN b I s₁ s₂).mp
        (by convert htr using 1; exact Segmentation.ext (by simpa using hparts.symm))
      have hs₁_tr : isTruncSeg q (voidSegment b 0 n hnN) (subMonomerSet I 0 n) l s₁' := by
        intro x hx; simpa [s₁'] using htr_cat.1 x hx
      have hs₁_no : ∀ r ∈ Finset.Ioo kA n, ¬ s₁'.hasBoundaryAt r := fun r hr hbr ↦ by
        apply hno r hr
        rw [← hseg_eq, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (by have := (Finset.mem_Ioo.mp hr).2; omega)]
        exact hbr
      exact ⟨(s₁', s₂), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_tr⟩, hs₁_no⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr_cat.2⟩⟩, hseg_eq⟩)
    fun p _ ↦ by
      have hv := cylSegWavefn_voidSegment_append hq (Nat.zero_le n) hnN le_rfl γ b p.1 p.2
      have h1 := congrArg (cylSectorCast q γ (Nat.sub_zero N)) hv
      rw [cylSectorCast_trans] at h1
      rw [← h1, ← cylSegWavefn_cast_sub_zero q γ b]
      exact congrArg (cylSegWavefn q γ b) (Segmentation.ext (by simp))

/-- Last-renewal slice `⊙` factorization on `[0, N)` (`m ≤ kB < N`, `0 < l`). -/
theorem lastRen_slice_eq_odot {q N kB m : ℕ} (hq : 1 ≤ q) (hkB_lt : kB < N)
    (hm_le : m ≤ kB) {A B : LocalObs} (hl : 0 < obsDist A B / 3)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    let I := truncIntervalAB q b A B
    let l := obsDist A B / 3
    let F_last := (Finset.univ.filter (isTruncSeg q (voidSegment b m N le_rfl)
        (subMonomerSet I m N) l)).filter
      (fun s₂ : Segmentation (N - m) ↦ ∀ r ∈ Finset.Ioc m kB, ¬ s₂.hasBoundaryAt (r - m))
    ∑ seg ∈ (Finset.univ.filter (isTruncSeg q b I l)).filter
        (fun s : Segmentation N ↦ (s.locateMonomer hkB_lt).1.M₁ = m),
        cylSegWavefn q γ b seg =
      cylSectorCast q γ (by omega : (m - 0) + (N - m) = N)
        (cylOdot q γ (voidSegment b 0 m (hm_le.trans hkB_lt.le))
          (cylBlockWavefnAB q γ b A B 0 m (hm_le.trans hkB_lt.le))
          (∑ s₂ ∈ F_last, cylSegWavefn q γ (voidSegment b m N le_rfl) s₂)) := by
  intro I l F_last
  have hmN : m ≤ N := hm_le.trans hkB_lt.le
  rw [cylBlockWavefnAB_def, cylTruncWavefn_def, clm_sum_apply₂, map_sum]
  simp_rw [map_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p _ ↦ (p.1.append p.2).cast (by omega))
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have ht1' := (Finset.mem_filter.mp hp1).2
      obtain ⟨ht2, hno2⟩ := Finset.mem_filter.mp hp2
      have ht2' := (Finset.mem_filter.mp ht2).2
      let sN0 : Segmentation (N - 0) := (p.1.append p.2).cast (by omega)
      have htr0 : isTruncSeg q (voidSegment b 0 N le_rfl) (subMonomerSet I 0 N) l sN0 :=
        (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le m) hmN le_rfl b I p.1 p.2).mpr
          ⟨ht1', ht2'⟩
      have htr : isTruncSeg q b I l (sN0.cast (Nat.sub_zero N)) := isTruncSeg_cast_sub_zero b htr0
      have hbm : ((p.1.append p.2).cast (by omega) : Segmentation N).hasBoundaryAt m := by
        rw [Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_self] using p.2.hasBoundaryAt_zero
      have hno : ∀ r ∈ Finset.Ioc m kB,
          ¬ ((p.1.append p.2).cast (by omega) : Segmentation N).hasBoundaryAt r := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
        rw [Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_zero] using hno2 r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩,
        lastRen_eq_of_boundary hkB_lt hm_le hbm hno⟩)
    (fun p₁ _ p₂ _ h ↦ Segmentation.append_injective
      (Segmentation.ext (by simpa using congrArg Segmentation.parts h)))
    (fun seg hseg ↦ by
      obtain ⟨htr_f, hlr⟩ := Finset.mem_filter.mp hseg
      have htr := (Finset.mem_filter.mp htr_f).2
      obtain ⟨_, hbm, hno⟩ := lastRen_spec hkB_lt seg
      rw [hlr] at hbm hno
      obtain ⟨_, s₁, s₂, hparts⟩ := hbm
      let s₁' : Segmentation (m - 0) := s₁.cast (Nat.sub_zero m).symm
      have hseg_eq : (s₁'.append s₂).cast (by omega) = seg :=
        Segmentation.ext (by simpa [s₁'] using hparts.symm)
      have htr_cat := (isTruncSeg_append_iff q hl hmN b I s₁ s₂).mp
        (by convert htr using 1; exact Segmentation.ext (by simpa using hparts.symm))
      have hs₁_tr : isTruncSeg q (voidSegment b 0 m hmN) (subMonomerSet I 0 m) l s₁' := by
        intro x hx; simpa [s₁'] using htr_cat.1 x hx
      have hs₂_no : ∀ r ∈ Finset.Ioc m kB, ¬ s₂.hasBoundaryAt (r - m) := fun r hr hbr ↦ by
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
        apply hno r hr
        rw [← hseg_eq, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_zero] using hbr
      exact ⟨(s₁', s₂), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_tr⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr_cat.2⟩, hs₂_no⟩⟩,
        hseg_eq⟩)
    fun p _ ↦ by
      have hv := cylSegWavefn_voidSegment_append hq (Nat.zero_le m) hmN le_rfl γ b p.1 p.2
      have h1 := congrArg (cylSectorCast q γ (Nat.sub_zero N)) hv
      rw [cylSectorCast_trans] at h1
      rw [← h1, ← cylSegWavefn_cast_sub_zero q γ b]
      exact congrArg (cylSegWavefn q γ b) (Segmentation.ext (by simp))

/-- Joint `(n, m)` renewal slice three-factor `⊙` decomposition (`kA < n ≤ m ≤ kB < N`, `0 < l`). -/
theorem bothRen_slice_eq_odot {q N kA kB n m : ℕ} (hq : 1 ≤ q) (hkA_lt : kA < N)
    (hkB_lt : kB < N) (hn_gt : kA < n) (hnm : n ≤ m) (hm_le : m ≤ kB)
    {A B : LocalObs} (hl : 0 < obsDist A B / 3) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    let I := truncIntervalAB q b A B
    let l := obsDist A B / 3
    let hmN : m ≤ N := hm_le.trans hkB_lt.le
    let hnN : n ≤ N := hnm.trans hmN
    let F_first := (Finset.univ.filter (isTruncSeg q (voidSegment b 0 n hnN)
        (subMonomerSet I 0 n) l)).filter
      (fun s₁ : Segmentation (n - 0) ↦ ∀ r ∈ Finset.Ioo kA n, ¬ s₁.hasBoundaryAt r)
    let F_last := (Finset.univ.filter (isTruncSeg q (voidSegment b m N le_rfl)
        (subMonomerSet I m N) l)).filter
      (fun s₂ : Segmentation (N - m) ↦ ∀ r ∈ Finset.Ioc m kB, ¬ s₂.hasBoundaryAt (r - m))
    ∑ seg ∈ (Finset.univ.filter (isTruncSeg q b I l)).filter
        (fun s : Segmentation N ↦
          (s.locateMonomer hkA_lt).1.M₁ + (s.locateMonomer hkA_lt).1.M₂ = n ∧
            (s.locateMonomer hkB_lt).1.M₁ = m),
        cylSegWavefn q γ b seg =
      cylSectorCast q γ (by omega : (m - 0) + (N - m) = N)
        (cylOdot q γ (voidSegment b 0 m hmN)
          (cylSectorCast q γ (by omega : (n - 0) + (m - n) = m - 0)
            (cylOdot q γ (voidSegment b 0 n hnN)
              (∑ s₁ ∈ F_first, cylSegWavefn q γ (voidSegment b 0 n hnN) s₁)
              (cylBlockWavefnAB q γ b A B n m hmN)))
          (∑ s₂ ∈ F_last, cylSegWavefn q γ (voidSegment b m N le_rfl) s₂)) := by
  intro I l hmN hnN F_first F_last
  let T_mid := Finset.univ.filter
    (isTruncSeg q (voidSegment b n m hmN) (subMonomerSet I n m) l)
  have hmid_exp : cylSectorCast q γ (by omega : (n - 0) + (m - n) = m - 0)
        (cylOdot q γ (voidSegment b 0 n hnN)
          (∑ s₁ ∈ F_first, cylSegWavefn q γ (voidSegment b 0 n hnN) s₁)
          (cylBlockWavefnAB q γ b A B n m hmN)) =
      ∑ p12 ∈ F_first ×ˢ T_mid,
        cylSegWavefn q γ (voidSegment b 0 m hmN) ((p12.1.append p12.2).cast (by omega)) := by
    rw [cylBlockWavefnAB_def, cylTruncWavefn_def, clm_sum_apply₂, map_sum]
    simp_rw [map_sum]
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun p12 _ ↦
      (cylSegWavefn_voidSegment_append hq (Nat.zero_le n) hnm hmN γ b p12.1 p12.2).symm
  rw [hmid_exp, clm_sum_apply₂, map_sum]
  simp_rw [map_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun q3 _ ↦
      ((((q3.1.1.append q3.1.2).cast (by omega) : Segmentation (m - 0)).append q3.2).cast
        (by omega)))
    (fun q3 hq3 ↦ by
      obtain ⟨hp12, hp3⟩ := Finset.mem_product.mp hq3
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
      obtain ⟨ht1, hno1⟩ := Finset.mem_filter.mp hp1
      have ht1' := (Finset.mem_filter.mp ht1).2
      have ht2' := (Finset.mem_filter.mp hp2).2
      obtain ⟨ht3, hno3⟩ := Finset.mem_filter.mp hp3
      have ht3' := (Finset.mem_filter.mp ht3).2
      let s0m : Segmentation (m - 0) := (q3.1.1.append q3.1.2).cast (by omega)
      have htr0m : isTruncSeg q (voidSegment b 0 m hmN) (subMonomerSet I 0 m) l s0m :=
        (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le n) hnm hmN b I q3.1.1 q3.1.2).mpr
          ⟨ht1', ht2'⟩
      let sN0 : Segmentation (N - 0) := (s0m.append q3.2).cast (by omega)
      have htr0 : isTruncSeg q (voidSegment b 0 N le_rfl) (subMonomerSet I 0 N) l sN0 :=
        (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le m) hmN le_rfl b I s0m q3.2).mpr
          ⟨htr0m, ht3'⟩
      have htr : isTruncSeg q b I l (sN0.cast (Nat.sub_zero N)) := isTruncSeg_cast_sub_zero b htr0
      let seg : Segmentation N := sN0.cast (Nat.sub_zero N)
      have hbn : seg.hasBoundaryAt n := by
        dsimp only [seg, sN0, s0m]
        rw [Segmentation.hasBoundaryAt_cast, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (by omega),
          Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_self] using q3.1.2.hasBoundaryAt_zero
      have hno_n : ∀ r ∈ Finset.Ioo kA n, ¬ seg.hasBoundaryAt r := by
        intro r hr
        have hr_lt : r < n := (Finset.mem_Ioo.mp hr).2
        dsimp only [seg, sN0, s0m]
        rw [Segmentation.hasBoundaryAt_cast, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (by omega),
          Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (by omega)]
        exact hno1 r hr
      have hbm : seg.hasBoundaryAt m := by
        dsimp only [seg, sN0]
        rw [Segmentation.hasBoundaryAt_cast, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_self] using q3.2.hasBoundaryAt_zero
      have hno_m : ∀ r ∈ Finset.Ioc m kB, ¬ seg.hasBoundaryAt r := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
        dsimp only [seg, sN0]
        rw [Segmentation.hasBoundaryAt_cast, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ (by omega) (by omega)]
        simpa [Nat.sub_zero] using hno3 r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩,
        ⟨firstRen_eq_of_boundary hkA_lt hn_gt hbn hno_n,
         lastRen_eq_of_boundary hkB_lt hm_le hbm hno_m⟩⟩)
    (fun x _ y _ h ↦ by
      have hp := congrArg Segmentation.parts h
      obtain ⟨e0m, e3⟩ := Prod.mk.inj (Segmentation.append_injective
        (Segmentation.ext (by
          simpa only [Segmentation.parts_cast] using hp)))
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Segmentation.append_injective
        (Segmentation.ext (by
          simpa only [Segmentation.parts_cast] using (congrArg Segmentation.parts e0m))))
      exact Prod.ext (Prod.ext e1 e2) e3)
    (fun seg hseg ↦ by
      obtain ⟨htr_f, hfr, hlr⟩ := Finset.mem_filter.mp hseg
      have htr := (Finset.mem_filter.mp htr_f).2
      obtain ⟨_, _, hbn, hno_n⟩ := firstRen_spec hkA_lt seg
      obtain ⟨_, hbm, hno_m⟩ := lastRen_spec hkB_lt seg
      rw [hfr] at hbn hno_n
      rw [hlr] at hbm hno_m
      obtain ⟨_, s0m, s₃, hp_m⟩ := hbm
      have hseg_m : (s0m.append s₃).cast (Nat.add_sub_of_le hmN) = seg :=
        Segmentation.ext (by simpa using hp_m.symm)
      have htr_m := (isTruncSeg_append_iff q hl hmN b I s0m s₃).mp (hseg_m ▸ htr)
      have hb_s0m : s0m.hasBoundaryAt n := by
        rw [← hseg_m, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ hnm] at hbn
        exact hbn
      obtain ⟨_, s₁, s₂, hp_n⟩ := hb_s0m
      let s₁' : Segmentation (n - 0) := s₁.cast (Nat.sub_zero n).symm
      let s0m' : Segmentation (m - 0) := (s₁'.append s₂).cast (by omega)
      have hs0m_eq : s0m'.cast (Nat.sub_zero m) = s0m :=
        Segmentation.ext (by simpa [s0m', s₁'] using hp_n.symm)
      have htr0m' : isTruncSeg q (voidSegment b 0 m hmN) (subMonomerSet I 0 m) l s0m' := by
        intro x hx; rw [← hs0m_eq] at htr_m; exact htr_m.1 x hx
      obtain ⟨htr1, htr2⟩ :=
        (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le n) hnm hmN b I s₁' s₂).mp htr0m'
      have hs₁_no : ∀ r ∈ Finset.Ioo kA n, ¬ s₁'.hasBoundaryAt r := fun r hr hbr ↦ by
        have hr_lt : r < n := (Finset.mem_Ioo.mp hr).2
        apply hno_n r hr
        rw [← hseg_m, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (hr_lt.le.trans hnm), ← hs0m_eq,
          Segmentation.hasBoundaryAt_cast, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_le _ _ (by omega)]
        exact hbr
      have hs₃_no : ∀ r ∈ Finset.Ioc m kB, ¬ s₃.hasBoundaryAt (r - m) := fun r hr hbr ↦ by
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
        apply hno_m r hr
        rw [← hseg_m, Segmentation.hasBoundaryAt_cast,
          Segmentation.hasBoundaryAt_append_ge _ _ hr1.le (by omega)]
        exact hbr
      refine ⟨((s₁', s₂), s₃), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr1⟩, hs₁_no⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr_m.2⟩, hs₃_no⟩⟩, ?_⟩
      exact Segmentation.ext (by
        have hp_n' : s₁'.parts ++ s₂.parts = s0m.parts := by simpa [s₁'] using hp_n.symm
        simp [hp_n', hp_m]))
    fun q3 _ ↦ by
      let s0m : Segmentation (m - 0) := (q3.1.1.append q3.1.2).cast (by omega)
      have hv := cylSegWavefn_voidSegment_append hq (Nat.zero_le m) hmN le_rfl γ b s0m q3.2
      have h1 := congrArg (cylSectorCast q γ (Nat.sub_zero N)) hv
      rw [cylSectorCast_trans] at h1
      rw [← h1, ← cylSegWavefn_cast_sub_zero q γ b]
      exact congrArg (cylSegWavefn q γ b) (Segmentation.ext (by simp [s0m]))

/-- Desert vanishing of `f_A(n)`: when `A.maxSupp + q + l ≤ elemBound q b n` (`kA < n ≤ N`), every
`s₁ ∈ F_first n` has a boundary at `kA` (or `kA = 0`) and `A.maxSupp + q < P_{kA + 1}`, so
`⟪u_first n, A (u_first n)⟫ = 0`. -/
theorem fA_eq_zero_of_desert {q N n : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {A B : LocalObs} (hsep : A.maxSupp < B.minSupp)
    (hn_gt : elemBlockIdx q b A.maxSupp < n) (hnN : n ≤ N)
    (hkA_I : elemBlockIdx q b A.maxSupp ∈ truncIntervalAB q b A B)
    (hl : 1 ≤ obsDist A B / 3)
    (hdesert_n : A.maxSupp + q + obsDist A B / 3 ≤ elemBound q b n) :
    let I := truncIntervalAB q b A B
    let l := obsDist A B / 3
    let F_first := (Finset.univ.filter (isTruncSeg q (voidSegment b 0 n hnN)
        (subMonomerSet I 0 n) l)).filter
      (fun s₁ : Segmentation (n - 0) ↦
        ∀ r ∈ Finset.Ioo (elemBlockIdx q b A.maxSupp) n, ¬ s₁.hasBoundaryAt r)
    let u_first := ∑ s₁ ∈ F_first, cylSegWavefn q γ (voidSegment b 0 n hnN) s₁
    ⟪(coreOfSector q γ (n - 0) u_first : CylFockSpace q γ),
      (A.toEnd q γ (coreOfSector q γ (n - 0) u_first) : CylFockSpace q γ)⟫_ℂ = 0 := by
  intro I l F_first u_first
  set kA := elemBlockIdx q b A.maxSupp
  let b₀ := voidSegment b 0 n hnN
  have hkA_lt0 : kA < n - 0 := by omega
  have hkA_subI : kA ∈ subMonomerSet I 0 n :=
    mem_subMonomerSet_iff.mpr ⟨hkA_lt0, by simpa using hkA_I⟩
  have heb_eq : ∀ r ≤ n - 0, elemBound q b₀ r = elemBound q b r := fun r hr ↦ by
    simpa [b₀] using elemBound_voidSegment q b hnN (by omega : r ≤ n - 0)
  have hAN₀ : A.maxSupp < elemBound q b₀ (n - 0) := by
    rw [heb_eq (n - 0) le_rfl, Nat.sub_zero]; omega
  have hkA_lo : elemBound q b kA ≤ A.maxSupp := elemBound_elemBlockIdx_le b A.maxSupp
  have hidx_eq : elemBlockIdx q b₀ A.maxSupp = kA := by
    refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
    · obtain ⟨hr_lt, hr_le⟩ := Finset.mem_filter.mp hr
      rw [heb_eq r (Finset.mem_range.mp hr_lt).le] at hr_le
      dsimp only [id]
      by_contra hgt; push Not at hgt
      have hge := (elemBound_mono q b (show kA + 1 ≤ r by omega)).trans hr_le
      have hkA_hi : A.maxSupp < elemBound q b (kA + 1) :=
        lt_elemBound_elemBlockIdx_succ b (by have := elemBound_mono q b hnN; omega)
      exact hkA_hi.not_ge hge
    · refine Finset.le_sup (f := id) (b := kA) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hkA_lt0, ?_⟩)
      rw [heb_eq kA hkA_lt0.le]; exact hkA_lo
  have hs₁_prop : ∀ s₁ ∈ F_first,
      (kA = 0 ∨ s₁.hasBoundaryAt kA) ∧ A.maxSupp + q < elemBound q b₀ (kA + 1) := by
    intro s₁ hs₁
    obtain ⟨ht1, hno1⟩ := Finset.mem_filter.mp hs₁
    have htr1 := (Finset.mem_filter.mp ht1).2
    obtain ⟨hf_gt, hf_le, hfb, _⟩ := firstRen_spec hkA_lt0 s₁
    set f := (s₁.locateMonomer hkA_lt0).1.M₁ + (s₁.locateMonomer hkA_lt0).1.M₂
    have hf_eq : f = n := by
      by_contra hne
      exact hno1 f (Finset.mem_Ioo.mpr ⟨hf_gt, by omega⟩) hfb
    let sp := (s₁.locateMonomer hkA_lt0).1
    have hto : sp.toSeg = s₁ := (s₁.locateMonomer hkA_lt0).2
    have hact := htr1 kA hkA_subI
    rw [← hto, monomerActiveLen_toSeg q hkA_lt0 b₀ sp,
      irredSegLen_voidSegment q b₀ (by have := sp.M₂_pos; omega) (by have := sp.sum_eq; omega),
      heb_eq (sp.M₁ + sp.M₂) (by have := sp.sum_eq; omega),
      heb_eq (sp.M₁ + 1) (by have := sp.M₂_pos; have := sp.sum_eq; omega)] at hact
    change elemBound q b f - elemBound q b (sp.M₁ + 1) < l at hact
    rw [hf_eq] at hact
    have hM1_eq : sp.M₁ = kA := by
      by_contra hne
      have hlt : sp.M₁ + 1 ≤ kA := by have := sp.le_idx; omega
      have hle_kA : elemBound q b (sp.M₁ + 1) ≤ A.maxSupp :=
        (elemBound_mono q b hlt).trans hkA_lo
      omega
    have hdes : A.maxSupp + q < elemBound q b₀ (kA + 1) := by
      rw [heb_eq (kA + 1) (by omega), ← hM1_eq]; omega
    refine ⟨Or.inr (hto ▸ (sp.hasBoundaryAt_toSeg_iff hkA_lt0).mpr hM1_eq), hdes⟩
  let emb : CylFockCore q γ →ₗ[ℂ] CylFockSpace q γ := Submodule.subtype _
  have hemb : ∀ z : CylFockCore q γ, (z : CylFockSpace q γ) = emb z := fun _ ↦ rfl
  dsimp only [u_first]
  rw [hemb, hemb, map_sum, map_sum, map_sum, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun s₁ hs₁ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
  obtain ⟨hb₁, hdes⟩ := hs₁_prop s₁ hs₁
  obtain ⟨hb₂, _⟩ := hs₁_prop s₂ hs₂
  rw [← hidx_eq] at hb₁ hb₂ hdes
  exact (inner_segWavefn_A_and_AB_eq_zero_of_kA_desert hq γ b₀ hsep hAN₀ hdes hb₁ hb₂).1

end RenewalSlices

end Papers.arxiv_2601_12165

end
