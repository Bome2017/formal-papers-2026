module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeriya Kirova, "Formal Matrix Rings with the Involution Property", arXiv:2610.04709,
https://arxiv.org/abs/2610.04709. Original paper copyright (c) 2026 Valeriya Kirova, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_04709/README.md. -/

public import PaperLib.RingTheory.Idempotents.InvolutionClean
public import PaperLib.RingTheory.Morita.FormalMatrix.Block

/-!
# Involutions and the Involution Property in `2 × 2` Upper-Triangular Matrix Rings

Formalizes Lemma 1 and Proposition 1 of Valeriya Kirova, *Formal Matrix Rings with the Involution
Property* (`arXiv:2610.04709`), executing the paper's matrix-squaring and block-decomposition
proofs directly on `FormalTriangular`.

In `main__2_.tex`, Lemma 1 states the involution characterization for `FormalTriangular R S M` under
the additional standing assumption that `R` and `S` have the involution property; since the proof
never uses that assumption, `lemma5_isInvolutionElem_iff` drops it (strictly generalizing the
source statement). Proposition 1 (`proposition6_hasInvolutionProperty_iff`) proves both necessity
and sufficiency directly using Lemma 1 (`lemma5_isInvolutionElem_iff`).

## Main declarations

* `Papers.arxiv_2610_04709.lemma5_isInvolutionElem_iff`: Lemma 1 (`FormalTriangular R S M`
  involution characterization, generalizing the source by omitting unused diagonal involution
  hypotheses on `R` and `S`).
* `Papers.arxiv_2610_04709.proposition6_hasInvolutionProperty_iff`: Proposition 1 (`2 × 2`
  upper-triangular formal matrix ring has the involution property iff both diagonal rings do).

## Source correspondence

* `main__2_.tex` (`arXiv:2610.04709`):
  * Lemma 1 (L195--L254): `Papers.arxiv_2610_04709.lemma5_isInvolutionElem_iff`.
  * Proposition 1 (L256--L309): `Papers.arxiv_2610_04709.proposition6_hasInvolutionProperty_iff`.
-/

public section

namespace Papers.arxiv_2610_04709

open MulOpposite

section UpperTriangular

variable {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

/-- A matrix `⟨r, m, s⟩` in the upper-triangular formal matrix ring `FormalTriangular R S M` is
an involution if and only if `r` and `s` are involutions and `r • m = -(op s • m)`. (Applies to
arbitrary rings `R` and `S` without requiring the involution property on the diagonal.) -/
private lemma ft_isUnit_iff (x : FormalTriangular R S M) :
    IsUnit x ↔ IsUnit x.fst ∧ IsUnit x.snd := by
  constructor
  · rintro ⟨⟨u, v, huv, hvu⟩, rfl⟩
    have hf1 : u.fst * v.fst = 1 := by
      simpa [FormalTriangular.mul_fst, FormalTriangular.one_fst] using
        congrArg FormalTriangular.fst huv
    have hf2 : v.fst * u.fst = 1 := by
      simpa [FormalTriangular.mul_fst, FormalTriangular.one_fst] using
        congrArg FormalTriangular.fst hvu
    have hs1 : u.snd * v.snd = 1 := by
      simpa [FormalTriangular.mul_snd, FormalTriangular.one_snd] using
        congrArg FormalTriangular.snd huv
    have hs2 : v.snd * u.snd = 1 := by
      simpa [FormalTriangular.mul_snd, FormalTriangular.one_snd] using
        congrArg FormalTriangular.snd hvu
    exact ⟨⟨⟨u.fst, v.fst, hf1, hf2⟩, rfl⟩, ⟨⟨u.snd, v.snd, hs1, hs2⟩, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let v : FormalTriangular R S M :=
      ⟨(↑a⁻¹ : R), -((↑a⁻¹ : R) • (op (↑b⁻¹ : S) • x.offDiag)), (↑b⁻¹ : S)⟩
    refine ⟨⟨x, v, ?_, ?_⟩, rfl⟩
    · rw [FormalTriangular.ext_iff]
      simp only [FormalTriangular.mul_fst, FormalTriangular.mul_offDiag,
        FormalTriangular.mul_snd, FormalTriangular.one_fst, FormalTriangular.one_offDiag,
        FormalTriangular.one_snd, v, ← ha, ← hb]
      refine ⟨Units.mul_inv a, ?_, Units.mul_inv b⟩
      rw [smul_neg, ← mul_smul, Units.mul_inv, one_smul, neg_add_cancel]
    · rw [FormalTriangular.ext_iff]
      simp only [FormalTriangular.mul_fst, FormalTriangular.mul_offDiag,
        FormalTriangular.mul_snd, FormalTriangular.one_fst, FormalTriangular.one_offDiag,
        FormalTriangular.one_snd, v, ← ha, ← hb]
      refine ⟨Units.inv_mul a, ?_, Units.inv_mul b⟩
      rw [smul_neg, ← smul_comm (↑a⁻¹ : R) (op (b : S)), ← mul_smul, ← op_mul,
        Units.inv_mul, op_one, one_smul, add_neg_cancel]

private lemma ft_isUnit_mk_iff (r : R) (m : M) (s : S) :
    IsUnit (⟨r, m, s⟩ : FormalTriangular R S M) ↔ IsUnit r ∧ IsUnit s :=
  ft_isUnit_iff ⟨r, m, s⟩

theorem lemma5_isInvolutionElem_iff (r : R) (m : M) (s : S) :
    Ring.IsInvolutionElem (⟨r, m, s⟩ : FormalTriangular R S M) ↔
      Ring.IsInvolutionElem r ∧ Ring.IsInvolutionElem s ∧ r • m = -(op s • m) := by
  rw [Ring.isInvolutionElem_iff, FormalTriangular.ext_iff]
  simp only [sq, FormalTriangular.mul_fst, FormalTriangular.mul_offDiag, FormalTriangular.mul_snd,
    FormalTriangular.one_fst, FormalTriangular.one_offDiag, FormalTriangular.one_snd,
    ← Ring.isInvolutionElem_iff_mul_self, add_eq_zero_iff_eq_neg]
  tauto

/-- The `2 × 2` upper-triangular formal matrix ring `FormalTriangular R S M` has the involution
property if and only if both `R` and `S` have the involution property. -/
theorem proposition6_hasInvolutionProperty_iff :
    Ring.HasInvolutionProperty (FormalTriangular R S M) ↔
      Ring.HasInvolutionProperty R ∧ Ring.HasInvolutionProperty S := by
  constructor
  · intro hK
    refine ⟨⟨fun r ↦ ?_⟩, ⟨fun s ↦ ?_⟩⟩
    · obtain ⟨u, v, hu, hv, hsum⟩ := hK.hasInvolutionDecomp ⟨r, 0, 0⟩
      have huf : IsUnit u.fst := ((ft_isUnit_iff u).mp hu).1
      have hvf : Ring.IsInvolutionElem v.fst := (lemma5_isInvolutionElem_iff v.fst v.offDiag v.snd
        |>.mp hv).1
      have hrf : r = u.fst + v.fst := congrArg FormalTriangular.fst hsum
      exact ⟨u.fst, v.fst, huf, hvf, hrf⟩
    · obtain ⟨u, v, hu, hv, hsum⟩ := hK.hasInvolutionDecomp ⟨0, 0, s⟩
      have hus : IsUnit u.snd := ((ft_isUnit_iff u).mp hu).2
      have hvs : Ring.IsInvolutionElem v.snd := (lemma5_isInvolutionElem_iff v.fst v.offDiag v.snd
        |>.mp hv).2.1
      have hss : s = u.snd + v.snd := congrArg FormalTriangular.snd hsum
      exact ⟨u.snd, v.snd, hus, hvs, hss⟩
  · rintro ⟨hR, hS⟩
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨u₁, v₁, hu₁, hv₁, hsum₁⟩ := hR.hasInvolutionDecomp x.fst
    obtain ⟨u₂, v₂, hu₂, hv₂, hsum₂⟩ := hS.hasInvolutionDecomp x.snd
    refine ⟨⟨u₁, x.offDiag, u₂⟩, ⟨v₁, 0, v₂⟩, ?_, ?_, ?_⟩
    · exact (ft_isUnit_mk_iff u₁ x.offDiag u₂).mpr ⟨hu₁, hu₂⟩
    · exact (lemma5_isInvolutionElem_iff v₁ 0 v₂).mpr ⟨hv₁, hv₂, by simp⟩
    · ext
      · exact hsum₁
      · exact (add_zero x.offDiag).symm
      · exact hsum₂

end UpperTriangular

end Papers.arxiv_2610_04709
