module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.CodeC9C10

/-!
# Exact Latent Kernel and Rank Verification for Code `C_9` (`P = 768`)

Algebraic verification of the Appendix A block-constant kernel and binary matrix rank properties
of `\Psi_3` and `\Psi_3^{\mathsf T}` for the representative `(3, 12)` (`P = 768, n = 9216`)
affine-permutation-matrix CSS code `C_9` of Kenta Kasai, *Heuristic Search for Minimum-Distance
Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`).

## Main declarations

* Off-diagonal vanishing and explicit `\Psi_3` / `\Psi_3^{\mathsf T}` decomposition:
  `codeC9_psi_ne_three`, `codeC9_psi_three_eq`, `codeC9_psi_three_transpose_eq`,
  `codeC9_psi_three_ne_zero`.
* Exact `4`-block-constant kernels (`m = 4, Q = 192`):
  `codeC9_psi_three_checkedBy`, `codeC9_psi_three_transpose_checkedBy`.
* Exact kernel nullity and matrix rank (`dim Ker = 192, rank = 576`):
  `codeC9_psi_three_ker_finrank`, `codeC9_psi_three_transpose_ker_finrank`,
  `codeC9_psi_three_rank`, `codeC9_psi_three_transpose_rank`.
* Single-block and multi-block rank tests for Appendix A:
  `codeC9_psi_three_rank_test`, `codeC9_psi_three_transpose_rank_test`,
  `codeC9_latent_kernel_le`, `codeC9_latent_rank_test`.
* Dual stabilizer inclusions:
  `codeC9_codeX_euclideanDual_le_codeZ`, `codeC9_codeZ_euclideanDual_le_codeX`.

## Source correspondence

* Appendix A (`\label{app:latent-lower-en}`, `ub_en.tex` lines 1925--1955):
  `C_9` (`P = 768`) example establishing `\Ker(\Psi_3) = \Ker(\Psi_3^{\mathsf T}) = U_4(768)`,
  `\dim\Ker(\Psi_3) = 192`, `\rank(\Psi_3) = 576`, and verification of the rank-test hypotheses of
  Corollary A.3 needed to reduce exact latent bounds to a
  compressed latent image check.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Algebraic structure of `\Psi_3` and `\Psi_3^{\mathsf T}` on `C_9` -/

private lemma fin_natCast_zmod6 (i : Fin 6) : (i.val : ZMod 6) = ZMod.finEquiv 6 i := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  rfl

private lemma fin_natCast_zmod768 (p : Fin 768) : (p.val : ZMod 768) = ZMod.finEquiv 768 p := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt p.isLt]
  rfl

private lemma zmod_eq_natCast_of_val {P : ℕ} [NeZero P] {x : ZMod P} {n : ℕ}
    (h : x.val = n) : x = (n : ZMod P) := by
  rw [← ZMod.natCast_zmod_val x, h]

private lemma affineAPM_congr {P : ℕ} [NeZero P] {a₁ a₂ b₁ b₂ : ZMod P}
    {ha₁ : IsUnit a₁} {ha₂ : IsUnit a₂} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    affineAPM P a₁ b₁ ha₁ = affineAPM P a₂ b₂ ha₂ := by
  subst ha hb
  rfl

private lemma c9_aF_eq (u : Fin 6) :
    (codeC9Family.aF (u.val : ZMod 6) : ZMod 768) =
      ((match u.val with
        | 0 => 763 | 1 => 679 | 2 => 397 | 3 => 61 | 4 => 697 | _ => 373 : ℕ) : ZMod 768) :=
  zmod_eq_natCast_of_val (codeC9Family_params u).1

private lemma c9_bF_eq (u : Fin 6) :
    codeC9Family.bF (u.val : ZMod 6) =
      ((match u.val with
        | 0 => 435 | 1 => 69 | 2 => 330 | 3 => 18 | 4 => 612 | _ => 246 : ℕ) : ZMod 768) :=
  zmod_eq_natCast_of_val (codeC9Family_params u).2.1

private lemma c9_aG_eq (u : Fin 6) :
    (codeC9Family.aG (u.val : ZMod 6) : ZMod 768) =
      ((match u.val with
        | 0 => 289 | 1 => 257 | 2 => 625 | 3 => 41 | 4 => 193 | _ => 449 : ℕ) : ZMod 768) :=
  zmod_eq_natCast_of_val (codeC9Family_params u).2.2.1

private lemma c9_bG_eq (u : Fin 6) :
    codeC9Family.bG (u.val : ZMod 6) =
      ((match u.val with
        | 0 => 496 | 1 => 640 | 2 => 200 | 3 => 524 | 4 => 672 | _ => 672 : ℕ) : ZMod 768) :=
  zmod_eq_natCast_of_val (codeC9Family_params u).2.2.2

private lemma c9_psi_term_eq (u v : Fin 6) :
    ((codeC9Family.toAPMFamily.F (u.val : ZMod 6)).permMatrix (ZMod 2) *
        (codeC9Family.toAPMFamily.G (v.val : ZMod 6)).permMatrix (ZMod 2) +
      (codeC9Family.toAPMFamily.G (v.val : ZMod 6)).permMatrix (ZMod 2) *
        (codeC9Family.toAPMFamily.F (u.val : ZMod 6)).permMatrix (ZMod 2)) =
    (affineAPM 768 ((codeC9Family.aF (u.val : ZMod 6) : ZMod 768) *
          (codeC9Family.aG (v.val : ZMod 6) : ZMod 768))
        ((codeC9Family.aG (v.val : ZMod 6) : ZMod 768) * codeC9Family.bF (u.val : ZMod 6) +
          codeC9Family.bG (v.val : ZMod 6))
        ((codeC9Family.aF (u.val : ZMod 6)).isUnit.mul (codeC9Family.aG (v.val : ZMod 6)).isUnit) +
      affineAPM 768 ((codeC9Family.aG (v.val : ZMod 6) : ZMod 768) *
          (codeC9Family.aF (u.val : ZMod 6) : ZMod 768))
        ((codeC9Family.aF (u.val : ZMod 6) : ZMod 768) * codeC9Family.bG (v.val : ZMod 6) +
          codeC9Family.bF (u.val : ZMod 6))
        ((codeC9Family.aG (v.val : ZMod 6)).isUnit.mul
          (codeC9Family.aF (u.val : ZMod 6)).isUnit)) := by
  simp only [AffineAPMFamily.toAPMFamily_F, AffineAPMFamily.toAPMFamily_G, ← affineAPM_def,
    affineAPM_mul]

private lemma c9_comm_three_at (u v : Fin 6)
    (h : ((codeC9Family.aF (u.val : ZMod 6) : ZMod 768) * codeC9Family.bG (v.val : ZMod 6) +
        codeC9Family.bF (u.val : ZMod 6)) =
      ((codeC9Family.aG (v.val : ZMod 6) : ZMod 768) * codeC9Family.bF (u.val : ZMod 6) +
        codeC9Family.bG (v.val : ZMod 6))) :
    ((codeC9Family.toAPMFamily.F (u.val : ZMod 6)).permMatrix (ZMod 2) *
        (codeC9Family.toAPMFamily.G (v.val : ZMod 6)).permMatrix (ZMod 2) +
      (codeC9Family.toAPMFamily.G (v.val : ZMod 6)).permMatrix (ZMod 2) *
        (codeC9Family.toAPMFamily.F (u.val : ZMod 6)).permMatrix (ZMod 2)) = 0 := by
  simp only [AffineAPMFamily.toAPMFamily_F, AffineAPMFamily.toAPMFamily_G, ← affineAPM_def]
  rw [(affineAPM_comm_iff 768 _ _ _ _ _ _).mpr h]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- All off-diagonal mixed products `\Psi_r` (`r \ne 3`) vanish on `codeC9Family`. -/
theorem codeC9_psi_ne_three (r : ZMod 6) (hr : r ≠ 3) :
    codeC9Family.toAPMFamily.psi r = 0 := by
  refine affineAPMFamily_psi_eq_zero_of_comm codeC9Family r fun u ↦ ?_
  let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
  let vf : Fin 6 := ⟨(r - u).val, ZMod.val_lt _⟩
  have hru : r - u = (vf.val : ZMod 6) := (ZMod.natCast_zmod_val (r - u)).symm
  have hu : u = (uf.val : ZMod 6) := (ZMod.natCast_zmod_val u).symm
  rw [hru, hu, c9_aF_eq uf, c9_bF_eq uf, c9_aG_eq vf, c9_bG_eq vf]
  have hr_ne : r.val ≠ 3 :=
    fun h3 ↦ hr (by rw [← ZMod.natCast_zmod_val r, h3]; rfl)
  have hvf : (r.val + 6 - uf.val) % 6 = vf.val := by
    have hsub := zmod6_sub_nat r.val u.val (ZMod.val_lt r) (ZMod.val_lt u)
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hsub
    exact hsub.symm
  have hcheck : ∀ rv uv : Fin 6, rv.val ≠ 3 →
      let vv : Fin 6 := ⟨(rv.val + 6 - uv.val) % 6, Nat.mod_lt _ (by decide)⟩
      ((match uv.val with
          | 0 => 763 | 1 => 679 | 2 => 397 | 3 => 61 | 4 => 697 | _ => 373 : ℕ) : ZMod 768) *
        ((match vv.val with
          | 0 => 496 | 1 => 640 | 2 => 200 | 3 => 524 | 4 => 672 | _ => 672 : ℕ) : ZMod 768) +
        ((match uv.val with
          | 0 => 435 | 1 => 69 | 2 => 330 | 3 => 18 | 4 => 612 | _ => 246 : ℕ) : ZMod 768) =
      ((match vv.val with
          | 0 => 289 | 1 => 257 | 2 => 625 | 3 => 41 | 4 => 193 | _ => 449 : ℕ) : ZMod 768) *
        ((match uv.val with
          | 0 => 435 | 1 => 69 | 2 => 330 | 3 => 18 | 4 => 612 | _ => 246 : ℕ) : ZMod 768) +
        ((match vv.val with
          | 0 => 496 | 1 => 640 | 2 => 200 | 3 => 524 | 4 => 672 | _ => 672 : ℕ) : ZMod 768) := by
    decide
  have hc := hcheck ⟨r.val, ZMod.val_lt r⟩ uf hr_ne
  dsimp only at hc
  rwa [hvf] at hc

/-- Explicit affine-permutation-matrix expansion of `\Psi_3` on `codeC9Family`: only `u = 0` and
`u = 1` survive, giving pairs shifted by `192` and `384` modulo `768`. -/
theorem codeC9_psi_three_eq :
    codeC9Family.toAPMFamily.psi 3 =
      affineAPM 768 563 695 (isUnit_iff_exists_inv.mpr ⟨251, by decide⟩) +
        affineAPM 768 563 (695 + 192) (isUnit_iff_exists_inv.mpr ⟨251, by decide⟩) +
      (affineAPM 768 439 317 (isUnit_iff_exists_inv.mpr ⟨7, by decide⟩) +
        affineAPM 768 439 (317 + 384) (isUnit_iff_exists_inv.mpr ⟨7, by decide⟩)) := by
  rw [APMFamily.psi_def]
  have hsum : (∑ u : ZMod 6,
      ((codeC9Family.toAPMFamily.F u).permMatrix (ZMod 2) *
          (codeC9Family.toAPMFamily.G (3 - u)).permMatrix (ZMod 2) +
        (codeC9Family.toAPMFamily.G (3 - u)).permMatrix (ZMod 2) *
          (codeC9Family.toAPMFamily.F u).permMatrix (ZMod 2))) =
      ∑ i : Fin 6,
        ((codeC9Family.toAPMFamily.F (i.val : ZMod 6)).permMatrix (ZMod 2) *
            (codeC9Family.toAPMFamily.G (3 - (i.val : ZMod 6))).permMatrix (ZMod 2) +
          (codeC9Family.toAPMFamily.G (3 - (i.val : ZMod 6))).permMatrix (ZMod 2) *
            (codeC9Family.toAPMFamily.F (i.val : ZMod 6)).permMatrix (ZMod 2)) := by
    refine (Fintype.sum_equiv (ZMod.finEquiv 6).toEquiv _ _ fun i ↦ ?_).symm
    have hi : (ZMod.finEquiv 6).toEquiv i = (i.val : ZMod 6) := (fin_natCast_zmod6 i).symm
    rw [hi]
  rw [hsum, Fin.sum_univ_six]
  have hs0 : (3 : ZMod 6) - ((0 : Fin 6).val : ZMod 6) = ((3 : Fin 6).val : ZMod 6) := by decide
  have hs1 : (3 : ZMod 6) - ((1 : Fin 6).val : ZMod 6) = ((2 : Fin 6).val : ZMod 6) := by decide
  have hs2 : (3 : ZMod 6) - ((2 : Fin 6).val : ZMod 6) = ((1 : Fin 6).val : ZMod 6) := by decide
  have hs3 : (3 : ZMod 6) - ((3 : Fin 6).val : ZMod 6) = ((0 : Fin 6).val : ZMod 6) := by decide
  have hs4 : (3 : ZMod 6) - ((4 : Fin 6).val : ZMod 6) = ((5 : Fin 6).val : ZMod 6) := by decide
  have hs5 : (3 : ZMod 6) - ((5 : Fin 6).val : ZMod 6) = ((4 : Fin 6).val : ZMod 6) := by decide
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  have h2 := c9_comm_three_at 2 1 (by
    rw [c9_aF_eq 2, c9_bF_eq 2, c9_aG_eq 1, c9_bG_eq 1]; decide)
  have h3 := c9_comm_three_at 3 0 (by
    rw [c9_aF_eq 3, c9_bF_eq 3, c9_aG_eq 0, c9_bG_eq 0]; decide)
  have h4 := c9_comm_three_at 4 5 (by
    rw [c9_aF_eq 4, c9_bF_eq 4, c9_aG_eq 5, c9_bG_eq 5]; decide)
  have h5 := c9_comm_three_at 5 4 (by
    rw [c9_aF_eq 5, c9_bF_eq 5, c9_aG_eq 4, c9_bG_eq 4]; decide)
  rw [h2, h3, h4, h5, add_zero, add_zero, add_zero, add_zero]
  rw [c9_psi_term_eq 0 3, c9_psi_term_eq 1 2]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · refine affineAPM_congr ?_ ?_
    · rw [c9_aF_eq 0, c9_aG_eq 3]; decide
    · rw [c9_aG_eq 3, c9_bF_eq 0, c9_bG_eq 3]; decide
  · refine affineAPM_congr ?_ ?_
    · rw [c9_aG_eq 3, c9_aF_eq 0]; decide
    · rw [c9_aF_eq 0, c9_bG_eq 3, c9_bF_eq 0]; decide
  · refine affineAPM_congr ?_ ?_
    · rw [c9_aF_eq 1, c9_aG_eq 2]; decide
    · rw [c9_aG_eq 2, c9_bF_eq 1, c9_bG_eq 2]; decide
  · refine affineAPM_congr ?_ ?_
    · rw [c9_aG_eq 2, c9_aF_eq 1]; decide
    · rw [c9_aF_eq 1, c9_bG_eq 2, c9_bF_eq 1]; decide

private lemma zmod768_inv_eq (a b : ZMod 768) (hab : a * b = 1) (ha : IsUnit a) : a⁻¹ = b := by
  have hmul : a * a⁻¹ = 1 := by
    have hcop : Nat.Coprime a.val 768 := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact ha
    have hcoe := ZMod.coe_mul_inv_eq_one a.val hcop
    rwa [ZMod.natCast_zmod_val] at hcoe
  calc a⁻¹ = a⁻¹ * (a * b) := by rw [hab, mul_one]
    _ = (a * a⁻¹) * b := by ring
    _ = 1 * b := by rw [hmul]
    _ = b := one_mul b

/-- Explicit affine-permutation-matrix expansion of `\Psi_3^{\mathsf T}` on `codeC9Family`,
likewise consisting of two affine pairs shifted by `192` and `384` modulo `768`. -/
theorem codeC9_psi_three_transpose_eq :
    (codeC9Family.toAPMFamily.psi 3)ᵀ =
      affineAPM 768 251 659 (isUnit_iff_exists_inv.mpr ⟨563, by decide⟩) +
        affineAPM 768 251 (659 + 192) (isUnit_iff_exists_inv.mpr ⟨563, by decide⟩) +
      (affineAPM 768 7 85 (isUnit_iff_exists_inv.mpr ⟨439, by decide⟩) +
        affineAPM 768 7 (85 + 384) (isUnit_iff_exists_inv.mpr ⟨439, by decide⟩)) := by
  rw [codeC9_psi_three_eq, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add]
  rw [affineAPM_transpose, affineAPM_transpose, affineAPM_transpose, affineAPM_transpose]
  have h563inv : (563 : ZMod 768)⁻¹ = 251 :=
    zmod768_inv_eq 563 251 (by decide) (isUnit_iff_exists_inv.mpr ⟨251, by decide⟩)
  have h439inv : (439 : ZMod 768)⁻¹ = 7 :=
    zmod768_inv_eq 439 7 (by decide) (isUnit_iff_exists_inv.mpr ⟨7, by decide⟩)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · exact affineAPM_congr h563inv (by rw [h563inv]; decide)
  · exact affineAPM_congr h563inv (by rw [h563inv]; decide)
  · exact affineAPM_congr h439inv (by rw [h439inv]; decide)
  · exact affineAPM_congr h439inv (by rw [h439inv]; decide)

/-! ### Block-constant kernel characterization for the `C_9` `(\Psi_3, \Psi_3^{\mathsf T})` pairs -/

private lemma zmod2_pair_cancel : ∀ a b c d e f : ZMod 2,
    (a + b) + (e + f) = 0 → (c + d) + (f + e) = 0 → a + b + c + d = 0 := by
  decide

private lemma zmod2_four_elim : ∀ a b c d e f g : ZMod 2,
    (a + b) + (d + f) = 0 → (c + a) + (g + e) = 0 → d + e + f + g = 0 → b = c := by
  decide

private lemma zmod2_last_elim : ∀ a b c : ZMod 2, (a + b) + (c + c) = 0 → b = a := by
  decide

private lemma zmod768_period192_iff (a₀ a₁ : Units (ZMod 768)) (b₀ b₁ : ZMod 768)
    (ha₀ : (a₀ : ZMod 768) * 192 = 576) (ha₁ : (a₁ : ZMod 768) * 192 = 576)
    (w : ZMod 768 → ZMod 2) :
    (∀ z : ZMod 768,
      (w ((a₀ : ZMod 768) * z + b₀) + w ((a₀ : ZMod 768) * z + b₀ + 192)) +
        (w ((a₁ : ZMod 768) * z + b₁) + w ((a₁ : ZMod 768) * z + b₁ + 384)) = 0) ↔
      (∀ y : ZMod 768, w (y + 192) = w y) := by
  constructor
  · intro hE
    have h0_384 : (a₀ : ZMod 768) * 384 = 384 := by
      calc (a₀ : ZMod 768) * 384 = (a₀ : ZMod 768) * 192 * 2 := by ring
        _ = 576 * 2 := by rw [ha₀]
        _ = 384 := by decide
    have h1_384 : (a₁ : ZMod 768) * 384 = 384 := by
      calc (a₁ : ZMod 768) * 384 = (a₁ : ZMod 768) * 192 * 2 := by ring
        _ = 576 * 2 := by rw [ha₁]
        _ = 384 := by decide
    have h4 : ∀ y : ZMod 768, w y + w (y + 192) + w (y + 384) + w (y + 576) = 0 := by
      intro y
      let z : ZMod 768 := (a₀⁻¹ : Units (ZMod 768)) * (y - b₀)
      have hz0 : (a₀ : ZMod 768) * z + b₀ = y := by
        calc (a₀ : ZMod 768) * ((a₀⁻¹ : Units (ZMod 768)) * (y - b₀)) + b₀
            = ((a₀ : ZMod 768) * (a₀⁻¹ : Units (ZMod 768))) * (y - b₀) + b₀ := by ring
          _ = 1 * (y - b₀) + b₀ := by rw [Units.mul_inv]
          _ = y := by ring
      have hz0' : (a₀ : ZMod 768) * (z + 384) + b₀ = y + 384 := by
        calc (a₀ : ZMod 768) * (z + 384) + b₀
            = ((a₀ : ZMod 768) * z + b₀) + (a₀ : ZMod 768) * 384 := by ring
          _ = y + 384 := by rw [hz0, h0_384]
      have hz0'' : (a₀ : ZMod 768) * (z + 384) + b₀ + 192 = y + 576 := by
        calc (a₀ : ZMod 768) * (z + 384) + b₀ + 192 = y + 384 + 192 := by rw [hz0']
          _ = y + (384 + 192) := by ring
          _ = y + 576 := by rw [show (384 : ZMod 768) + 192 = 576 from by decide]
      let v : ZMod 768 := (a₁ : ZMod 768) * z + b₁
      have hz1' : (a₁ : ZMod 768) * (z + 384) + b₁ = v + 384 := by
        calc (a₁ : ZMod 768) * (z + 384) + b₁
            = ((a₁ : ZMod 768) * z + b₁) + (a₁ : ZMod 768) * 384 := by ring
          _ = v + 384 := by rw [h1_384]
      have hz1'' : (a₁ : ZMod 768) * (z + 384) + b₁ + 384 = v := by
        calc (a₁ : ZMod 768) * (z + 384) + b₁ + 384 = v + (384 + 384) := by rw [hz1']; ring
          _ = v + 0 := by rw [show (384 : ZMod 768) + 384 = 0 from by decide]
          _ = v := add_zero v
      have hEz := hE z
      have hEz' := hE (z + 384)
      rw [hz0] at hEz
      rw [hz0'', hz0', hz1'', hz1'] at hEz'
      exact zmod2_pair_cancel _ _ _ _ _ _ hEz hEz'
    have h384 : ∀ y : ZMod 768, w y = w (y + 384) := by
      intro y
      let z : ZMod 768 := (a₀⁻¹ : Units (ZMod 768)) * (y - 192 - b₀)
      let u : ZMod 768 := y - 192
      have hu : (a₀ : ZMod 768) * z + b₀ = u := by
        calc (a₀ : ZMod 768) * ((a₀⁻¹ : Units (ZMod 768)) * (y - 192 - b₀)) + b₀
            = ((a₀ : ZMod 768) * (a₀⁻¹ : Units (ZMod 768))) * (y - 192 - b₀) + b₀ := by ring
          _ = 1 * (y - 192 - b₀) + b₀ := by rw [Units.mul_inv]
          _ = u := by ring
      have hu192 : u + 192 = y := by dsimp only [u]; ring
      have hu576 : u + 576 = y + 384 := by
        calc u + 576 = (y - 192) + 576 := rfl
          _ = y + (576 - 192) := by ring
          _ = y + 384 := by rw [show (576 : ZMod 768) - 192 = 384 from by decide]
      have hz0' : (a₀ : ZMod 768) * (z + 192) + b₀ = u + 576 := by
        calc (a₀ : ZMod 768) * (z + 192) + b₀
            = ((a₀ : ZMod 768) * z + b₀) + (a₀ : ZMod 768) * 192 := by ring
          _ = u + 576 := by rw [hu, ha₀]
      have hz0'' : (a₀ : ZMod 768) * (z + 192) + b₀ + 192 = u := by
        calc (a₀ : ZMod 768) * (z + 192) + b₀ + 192 = u + (576 + 192) := by rw [hz0']; ring
          _ = u + 0 := by rw [show (576 : ZMod 768) + 192 = 0 from by decide]
          _ = u := add_zero u
      let v : ZMod 768 := (a₁ : ZMod 768) * z + b₁
      have hz1' : (a₁ : ZMod 768) * (z + 192) + b₁ = v + 576 := by
        calc (a₁ : ZMod 768) * (z + 192) + b₁
            = ((a₁ : ZMod 768) * z + b₁) + (a₁ : ZMod 768) * 192 := by ring
          _ = v + 576 := by rw [ha₁]
      have hz1'' : (a₁ : ZMod 768) * (z + 192) + b₁ + 384 = v + 192 := by
        calc (a₁ : ZMod 768) * (z + 192) + b₁ + 384 = v + (576 + 384) := by rw [hz1']; ring
          _ = v + 192 := by rw [show (576 : ZMod 768) + 384 = 192 from by decide]
      have hEz := hE z
      have hEz' := hE (z + 192)
      rw [hu, hu192] at hEz
      rw [hz0'', hz0', hu576, hz1'', hz1'] at hEz'
      exact zmod2_four_elim _ _ _ _ _ _ _ hEz hEz' (h4 v)
    intro y
    let z : ZMod 768 := (a₀⁻¹ : Units (ZMod 768)) * (y - b₀)
    have hz0 : (a₀ : ZMod 768) * z + b₀ = y := by
      calc (a₀ : ZMod 768) * ((a₀⁻¹ : Units (ZMod 768)) * (y - b₀)) + b₀
          = ((a₀ : ZMod 768) * (a₀⁻¹ : Units (ZMod 768))) * (y - b₀) + b₀ := by ring
        _ = 1 * (y - b₀) + b₀ := by rw [Units.mul_inv]
        _ = y := by ring
    let v : ZMod 768 := (a₁ : ZMod 768) * z + b₁
    have hEz := hE z
    rw [hz0, ← h384 v] at hEz
    exact zmod2_last_elim _ _ _ hEz
  · intro hw z
    have h384 : ∀ y : ZMod 768, w (y + 384) = w y := fun y ↦ by
      calc w (y + 384) = w ((y + 192) + 192) := by
            rw [add_assoc, show (192 : ZMod 768) + 192 = 384 from by decide]
        _ = w (y + 192) := hw _
        _ = w y := hw y
    rw [hw _, h384 _]
    have hsum : ∀ x y : ZMod 2, (x + x) + (y + y) = 0 := by decide
    exact hsum _ _

private lemma mem_blockConstantSubmodule_zmod768_iff (x : Fin 768 → ZMod 2) :
    x ∈ blockConstantSubmodule (m := 4) (Q := 192) rfl ↔
      ∀ y : ZMod 768, x ((ZMod.finEquiv 768).symm (y + 192)) = x ((ZMod.finEquiv 768).symm y) := by
  have hcast : ∀ (t : Fin 192) (j : Fin 4),
      ZMod.finEquiv 768 (blockIndexEquiv (m := 4) (Q := 192) rfl (t, j)) =
        (t.val : ZMod 768) + (j.val : ZMod 768) * 192 := fun t j ↦ by
    rw [← fin_natCast_zmod768, blockIndexEquiv_apply]
    push_cast
    ring
  constructor
  · intro hx y
    have hlift : x = blockLift (m := 4) (Q := 192) rfl
        (blockCompress (m := 4) (Q := 192) rfl x) :=
      (blockLift_blockCompress_of_mem (m := 4) (Q := 192) rfl hx).symm
    obtain ⟨p, rfl⟩ := (ZMod.finEquiv 768).surjective y
    obtain ⟨⟨t, j⟩, rfl⟩ := (blockIndexEquiv (m := 4) (Q := 192) rfl).surjective p
    rw [hcast t j]
    have hstep : ∀ (j' : Fin 4), x (blockIndexEquiv (m := 4) (Q := 192) rfl (t, j')) =
        blockCompress (m := 4) (Q := 192) rfl x t := fun j' ↦ by
      conv_lhs => rw [hlift]
      rw [blockLift_blockIndexEquiv]
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with
      hj | hj | hj | hj
    · have h1 : (t.val : ZMod 768) + (j.val : ZMod 768) * 192 + 192 =
          ZMod.finEquiv 768 (blockIndexEquiv (m := 4) (Q := 192) rfl (t, 1)) := by
        rw [hcast t 1, hj]
        change (t.val : ZMod 768) + (0 : ZMod 768) * 192 + 192 = (t.val : ZMod 768) + 1 * 192
        ring
      rw [h1, RingEquiv.symm_apply_apply, ← hcast t j, RingEquiv.symm_apply_apply, hstep 1, hstep j]
    · have h2 : (t.val : ZMod 768) + (j.val : ZMod 768) * 192 + 192 =
          ZMod.finEquiv 768 (blockIndexEquiv (m := 4) (Q := 192) rfl (t, 2)) := by
        rw [hcast t 2, hj]
        change (t.val : ZMod 768) + (1 : ZMod 768) * 192 + 192 = (t.val : ZMod 768) + 2 * 192
        ring
      rw [h2, RingEquiv.symm_apply_apply, ← hcast t j, RingEquiv.symm_apply_apply, hstep 2, hstep j]
    · have h3 : (t.val : ZMod 768) + (j.val : ZMod 768) * 192 + 192 =
          ZMod.finEquiv 768 (blockIndexEquiv (m := 4) (Q := 192) rfl (t, 3)) := by
        rw [hcast t 3, hj]
        change (t.val : ZMod 768) + (2 : ZMod 768) * 192 + 192 = (t.val : ZMod 768) + 3 * 192
        ring
      rw [h3, RingEquiv.symm_apply_apply, ← hcast t j, RingEquiv.symm_apply_apply, hstep 3, hstep j]
    · have h0 : (t.val : ZMod 768) + (j.val : ZMod 768) * 192 + 192 =
          ZMod.finEquiv 768 (blockIndexEquiv (m := 4) (Q := 192) rfl (t, 0)) := by
        rw [hcast t 0, hj]
        calc (t.val : ZMod 768) + ((3 : ℕ) : ZMod 768) * 192 + 192
            = (t.val : ZMod 768) + 768 := by ring
          _ = (t.val : ZMod 768) + 0 := by rw [show (768 : ZMod 768) = 0 from by decide]
          _ = (t.val : ZMod 768) + ((0 : Fin 4).val : ZMod 768) * 192 := by simp
      rw [h0, RingEquiv.symm_apply_apply, ← hcast t j, RingEquiv.symm_apply_apply, hstep 0, hstep j]
  · intro hw
    let xBar : Fin 192 → ZMod 2 := fun t ↦ x ((ZMod.finEquiv 768).symm (t.val : ZMod 768))
    have hstep : ∀ (t : Fin 192) (j : Fin 4),
        x (blockIndexEquiv (m := 4) (Q := 192) rfl (t, j)) = xBar t := fun t j ↦ by
      have h1 : x (blockIndexEquiv (m := 4) (Q := 192) rfl (t, j)) =
          x ((ZMod.finEquiv 768).symm ((t.val : ZMod 768) + (j.val : ZMod 768) * 192)) := by
        rw [← hcast t j, RingEquiv.symm_apply_apply]
      rw [h1]
      fin_cases j
      · simp [xBar]
      · simpa [xBar] using hw (t.val : ZMod 768)
      · calc x ((ZMod.finEquiv 768).symm ((t.val : ZMod 768) + 2 * 192))
            = x ((ZMod.finEquiv 768).symm (((t.val : ZMod 768) + 192) + 192)) := by ring_nf
          _ = x ((ZMod.finEquiv 768).symm ((t.val : ZMod 768) + 192)) := hw _
          _ = xBar t := hw _
      · calc x ((ZMod.finEquiv 768).symm ((t.val : ZMod 768) + 3 * 192))
            = x ((ZMod.finEquiv 768).symm ((((t.val : ZMod 768) + 192) + 192) + 192)) := by
              ring_nf
          _ = x ((ZMod.finEquiv 768).symm (((t.val : ZMod 768) + 192) + 192)) := hw _
          _ = x ((ZMod.finEquiv 768).symm ((t.val : ZMod 768) + 192)) := hw _
          _ = xBar t := hw _
    have hEq : x = blockLift (m := 4) (Q := 192) rfl xBar := by
      ext p
      obtain ⟨⟨t, j⟩, rfl⟩ := (blockIndexEquiv (m := 4) (Q := 192) rfl).surjective p
      rw [blockLift_blockIndexEquiv, hstep t j]
    rw [hEq]
    exact blockLift_mem_blockConstantSubmodule (m := 4) (Q := 192) rfl xBar

private lemma affineAPM_mulVec_zmod {P : ℕ} [NeZero P] (a b : ZMod P) (ha : IsUnit a)
    (w : Fin P → ZMod 2) (z : ZMod P) :
    (affineAPM P a b ha *ᵥ w) ((ZMod.finEquiv P).symm z) =
      w ((ZMod.finEquiv P).symm (a * z + b)) := by
  rw [affineAPM_def]
  simp only [Matrix.mulVec, dotProduct, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  congr 1
  apply (ZMod.finEquiv P).injective
  rw [finEquiv_affinePerm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

private lemma checkedBy_two_pair_eq_blockConstant
    (a₀ a₁ : Units (ZMod 768)) (b₀ b₁ : ZMod 768)
    (ha₀ : (a₀ : ZMod 768) * 192 = 576) (ha₁ : (a₁ : ZMod 768) * 192 = 576) :
    (affineAPM 768 (a₀ : ZMod 768) b₀ a₀.isUnit +
        affineAPM 768 (a₀ : ZMod 768) (b₀ + 192) a₀.isUnit +
      (affineAPM 768 (a₁ : ZMod 768) b₁ a₁.isUnit +
        affineAPM 768 (a₁ : ZMod 768) (b₁ + 384) a₁.isUnit)).checkedBy =
      blockConstantSubmodule (m := 4) (Q := 192) rfl := by
  ext x
  rw [Matrix.mem_checkedBy_iff, mem_blockConstantSubmodule_zmod768_iff]
  have heqv : (affineAPM 768 (a₀ : ZMod 768) b₀ a₀.isUnit +
        affineAPM 768 (a₀ : ZMod 768) (b₀ + 192) a₀.isUnit +
      (affineAPM 768 (a₁ : ZMod 768) b₁ a₁.isUnit +
        affineAPM 768 (a₁ : ZMod 768) (b₁ + 384) a₁.isUnit)) *ᵥ x = 0 ↔
      ∀ z : ZMod 768,
        (x ((ZMod.finEquiv 768).symm ((a₀ : ZMod 768) * z + b₀)) +
            x ((ZMod.finEquiv 768).symm ((a₀ : ZMod 768) * z + b₀ + 192))) +
          (x ((ZMod.finEquiv 768).symm ((a₁ : ZMod 768) * z + b₁)) +
            x ((ZMod.finEquiv 768).symm ((a₁ : ZMod 768) * z + b₁ + 384))) = 0 := by
    constructor
    · intro hx z
      have h := congrFun hx ((ZMod.finEquiv 768).symm z)
      simpa only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, affineAPM_mulVec_zmod,
        add_assoc] using h
    · intro hz
      ext p
      obtain ⟨z, rfl⟩ := (ZMod.finEquiv 768).symm.surjective p
      simpa only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, affineAPM_mulVec_zmod,
        add_assoc] using hz z
  rw [heqv]
  exact zmod768_period192_iff a₀ a₁ b₀ b₁ ha₀ ha₁ fun y ↦ x ((ZMod.finEquiv 768).symm y)

/-- The kernel of `\Psi_3` on `codeC9Family` is exactly the `4`-block-constant subspace
`U_4(768)`. -/
theorem codeC9_psi_three_checkedBy :
    (codeC9Family.toAPMFamily.psi 3).checkedBy =
      blockConstantSubmodule (m := 4) (Q := 192) rfl := by
  rw [codeC9_psi_three_eq]
  exact checkedBy_two_pair_eq_blockConstant
    (Units.mkOfMulEqOne 563 251 (by decide)) (Units.mkOfMulEqOne 439 7 (by decide))
    695 317 (by decide) (by decide)

/-- The kernel of `\Psi_3^{\mathsf T}` on `codeC9Family` is exactly the `4`-block-constant
subspace `U_4(768)`. -/
theorem codeC9_psi_three_transpose_checkedBy :
    (codeC9Family.toAPMFamily.psi 3)ᵀ.checkedBy =
      blockConstantSubmodule (m := 4) (Q := 192) rfl := by
  rw [codeC9_psi_three_transpose_eq]
  exact checkedBy_two_pair_eq_blockConstant
    (Units.mkOfMulEqOne 251 563 (by decide)) (Units.mkOfMulEqOne 7 439 (by decide))
    659 85 (by decide) (by decide)

/-! ### Exact kernel dimension, matrix rank, and Appendix A rank tests for `C_9` -/

private def blockConstantEquivFin192 :
    (Fin 192 → ZMod 2) ≃ₗ[ZMod 2] blockConstantSubmodule (m := 4) (Q := 192) rfl where
  toFun xBar := ⟨blockLift (m := 4) (Q := 192) rfl xBar,
    blockLift_mem_blockConstantSubmodule (m := 4) (Q := 192) rfl xBar⟩
  invFun x := blockCompress (m := 4) (Q := 192) rfl x.1
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv xBar := blockCompress_blockLift (m := 4) (Q := 192) rfl xBar
  right_inv x := Subtype.ext (blockLift_blockCompress_of_mem (m := 4) (Q := 192) rfl x.2)

private lemma finrank_blockConstantSubmodule_192 :
    Module.finrank (ZMod 2) (blockConstantSubmodule (m := 4) (Q := 192) rfl) = 192 := by
  rw [← LinearEquiv.finrank_eq blockConstantEquivFin192, Module.finrank_fin_fun]

private lemma checkedBy_eq_ker_mulVecLin {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    A.checkedBy = LinearMap.ker A.mulVecLin := by
  ext x
  rw [Matrix.mem_checkedBy_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Exact kernel nullity `\dim\Ker(\Psi_3) = 192` for `C_9`. -/
theorem codeC9_psi_three_ker_finrank :
    Module.finrank (ZMod 2) (LinearMap.ker (codeC9Family.toAPMFamily.psi 3).mulVecLin) = 192 := by
  rw [← checkedBy_eq_ker_mulVecLin, codeC9_psi_three_checkedBy, finrank_blockConstantSubmodule_192]

/-- Exact kernel nullity `\dim\Ker(\Psi_3^{\mathsf T}) = 192` for `C_9`. -/
theorem codeC9_psi_three_transpose_ker_finrank :
    Module.finrank (ZMod 2)
      (LinearMap.ker (codeC9Family.toAPMFamily.psi 3)ᵀ.mulVecLin) = 192 := by
  rw [← checkedBy_eq_ker_mulVecLin, codeC9_psi_three_transpose_checkedBy,
    finrank_blockConstantSubmodule_192]

/-- Exact binary rank `\mathrm{rank}(\Psi_3) = 576` for `C_9`. -/
theorem codeC9_psi_three_rank : (codeC9Family.toAPMFamily.psi 3).rank = 576 := by
  have h := LinearMap.finrank_range_add_finrank_ker (codeC9Family.toAPMFamily.psi 3).mulVecLin
  rw [codeC9_psi_three_ker_finrank, Module.finrank_fin_fun] at h
  change Module.finrank (ZMod 2) (LinearMap.range (codeC9Family.toAPMFamily.psi 3).mulVecLin) = 576
  omega

/-- Exact binary rank `\mathrm{rank}(\Psi_3^{\mathsf T}) = 576` for `C_9`. -/
theorem codeC9_psi_three_transpose_rank : (codeC9Family.toAPMFamily.psi 3)ᵀ.rank = 576 := by
  rw [Matrix.rank_transpose, codeC9_psi_three_rank]

/-- The latent mixed product `\Psi_3` of `C_9` is nonzero. -/
theorem codeC9_psi_three_ne_zero : codeC9Family.toAPMFamily.psi 3 ≠ 0 := by
  intro h
  have hr := codeC9_psi_three_rank
  rw [h, Matrix.rank_zero] at hr
  exact absurd hr (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_9`. -/
theorem codeC9_codeX_euclideanDual_le_codeZ : codeC9.codeX.euclideanDual ≤ codeC9.codeZ :=
  codeC9.codeX_euclideanDual_le_codeZ_iff.mpr codeC9_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_9`. -/
theorem codeC9_codeZ_euclideanDual_le_codeX : codeC9.codeZ.euclideanDual ≤ codeC9.codeX :=
  codeC9.codeZ_euclideanDual_le_codeX_iff.mpr codeC9_orthog

/-- Single-block rank test equality for `\Psi_3` on `C_9` at `(m, Q) = (4, 192)`. -/
theorem codeC9_psi_three_rank_test :
    (Matrix.fromRows (codeC9Family.toAPMFamily.psi 3)
        (blockConstTestMatrix (m := 4) (Q := 192) rfl)).rank =
      (codeC9Family.toAPMFamily.psi 3).rank :=
  (kernel_rank_test (m := 4) (Q := 192) rfl _).mp (le_of_eq codeC9_psi_three_checkedBy)

/-- Single-block rank test equality for `\Psi_3^{\mathsf T}` on `C_9` at `(m, Q) = (4, 192)`. -/
theorem codeC9_psi_three_transpose_rank_test :
    (Matrix.fromRows (codeC9Family.toAPMFamily.psi 3)ᵀ
        (blockConstTestMatrix (m := 4) (Q := 192) rfl)).rank =
      (codeC9Family.toAPMFamily.psi 3)ᵀ.rank :=
  (kernel_rank_test (m := 4) (Q := 192) rfl _).mp (le_of_eq codeC9_psi_three_transpose_checkedBy)

/-- Both mixed-product kernels on `C_9` lie inside the `4`-block-constant subspace `U_4(3 \cdot
768)`. -/
theorem codeC9_latent_kernel_le :
    (codeC9.HZ * codeC9.HXLat.transpose).checkedBy ≤
        multiBlockSubmodule (6 - 3) (m := 4) (Q := 192) rfl ∧
      (codeC9.HX * codeC9.HZLat.transpose).checkedBy ≤
        multiBlockSubmodule (6 - 3) (m := 4) (Q := 192) rfl := by
  rw [codeC9_def]
  exact ⟨(HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff codeC9Family.toAPMFamily
      codeC9_psi_ne_three (m := 4) (Q := 192) rfl).mpr
      (le_of_eq codeC9_psi_three_transpose_checkedBy),
    (HX_mul_HZLat_transpose_three_six_checkedBy_le_iff codeC9Family.toAPMFamily
      codeC9_psi_ne_three (m := 4) (Q := 192) rfl).mpr
      (le_of_eq codeC9_psi_three_checkedBy)⟩

/-- Both multi-block rank test equalities of Corollary A.3 hold for `C_9` at `(m, Q) = (4, 192)`.
-/
theorem codeC9_latent_rank_test :
    (Matrix.fromRows (codeC9.HZ * codeC9.HXLat.transpose)
        (multiBlockConstTestMatrix (6 - 3) (m := 4) (Q := 192) rfl)).rank =
        (codeC9.HZ * codeC9.HXLat.transpose).rank ∧
      (Matrix.fromRows (codeC9.HX * codeC9.HZLat.transpose)
        (multiBlockConstTestMatrix (6 - 3) (m := 4) (Q := 192) rfl)).rank =
        (codeC9.HX * codeC9.HZLat.transpose).rank := by
  rw [codeC9_def]
  exact (latent_kernel_rank_test codeC9Family.toAPMFamily 3 (by decide)
    (m := 4) (Q := 192) rfl).mp (codeC9_def ▸ codeC9_latent_kernel_le)

end Papers.arxiv_2604_15307

end
