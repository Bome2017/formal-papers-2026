module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Bas Peters, Julianne Chung,
   Matthias Chung, "Latent Space Inference via Paired Autoencoders", arXiv:2601.11397 (v1),
   https://arxiv.org/abs/2601.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_11397.Defs

/-!
# Residual and Reconstruction Error Bounds for Latent Space Inference

Formalization of Section 3.2 residual and reconstruction stability bounds for Latent Space
Inference (LSI) with Paired Autoencoders from Emma Hart, Bas Peters, Julianne Chung, and Matthias
Chung, *"Latent Space Inference via Paired Autoencoders"* (`arXiv:2601.11397v1`):

1. **Projected residual bound**: `proj_res_bound`,
   `proj_res_bound_on`, and `proj_res_bound_of_mem_S`.
2. **Reconstruction error bound (`\label{proposition}`, repaired)**: `lsi_error_bound_global_lip`
   (replacing the restricted upper Lipschitz factor `\beta_P / \alpha_P` with the global ratio
   `L_P / \alpha_P`) and `lsi_error_bound_of_mem_range` (retaining `\beta_P / \alpha_P` under
   the additional assumption `(d_y ∘ e_y)(y) ∈ S`), together with subset-restricted variants
   `lsi_error_bound_on_global_lip` and `lsi_error_bound_on_of_mem_range`.
3. **Forward-model projected residual bound (`\label{fact:actual_proj_res}`, repaired)**:
   `actual_proj_res_bound_global_lip`, `actual_proj_res_bound_of_autoY_mem`,
   `actual_proj_res_bound_of_fwd_mem`, `actual_proj_res_bound_of_mem_S`, and subset-restricted
   variants `actual_proj_res_bound_on_global_lip` and `actual_proj_res_bound_on_of_mem_S`.
4. **Intended-domain non-vacuity witness**: `exists_nonlinear_lsi_bound_witness` showing joint
   satisfiability of all stability hypotheses on a concrete nonlinear paired autoencoder with
   non-injective projection `P`.

## Source correspondence

From `main.tex` (`arXiv:2601.11397v1`, Section 3.2):

- `\label{fact:proj_res}`: `proj_res_bound`, `proj_res_bound_on`, `proj_res_bound_of_mem_S`.
- `\label{proposition}`: `lsi_error_bound_global_lip`, `lsi_error_bound_of_mem_range`,
  `lsi_error_bound_on_global_lip`, `lsi_error_bound_on_of_mem_range`.
- `\label{fact:actual_proj_res}`: `actual_proj_res_bound_global_lip`,
  `actual_proj_res_bound_of_autoY_mem`, `actual_proj_res_bound_of_fwd_mem`,
  `actual_proj_res_bound_of_mem_S`, `actual_proj_res_bound_on_global_lip`,
  `actual_proj_res_bound_on_of_mem_S`.

## Formalization Notes

In `arXiv:2601.11397v1`, Section 3.2, Proposition 1 and Statement 2 apply the restricted upper
Lipschitz constant `\beta_P` on `S` to
points `(d_y ∘ e_y)(y)` and `A(\widehat{x})` that are not assumed to belong to `S`. Both
unconditional global-`L_P` repairs and `S`-membership repairs are proved here; explicit Euclidean
counterexamples are formalized in `Papers.arxiv-2601.11397.ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11397

/-! ### 1. Projected Residual and Reconstruction Error Bounds -/

section ErrorBounds

/-- **Statement 1.** If `P : Y → Ysub` is globally `L_P`-Lipschitz
(`0 ≤ L_P`), `‖(d_y ∘ e_y)(w) - w‖ ≤ ε_y` for all `w : Y`, and `zHat` minimizes
`‖P (d_y z) - P y‖`, then `‖P (d_y zHat) - P y‖ ≤ L_P * ε_y`. -/
theorem proj_res_bound
    {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub)
    {LP εy : ℝ} (hLP : 0 ≤ LP) (hP : ∀ w₁ w₂ : Y, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    {y : Y} {zHat : ZY} (hzHat : IsObsLatentMin ae P (P y) zHat) :
    ‖P (ae.dy zHat) - P y‖ ≤ LP * εy := by
  calc ‖P (ae.dy zHat) - P y‖
      ≤ ‖P ((ae.dy ∘ ae.ey) y) - P y‖ := hzHat (ae.ey y)
    _ ≤ LP * ‖(ae.dy ∘ ae.ey) y - y‖ := hP ((ae.dy ∘ ae.ey) y) y
    _ ≤ LP * εy := mul_le_mul_of_nonneg_left (hAutoY y) hLP

/-- **Subset-restricted Statement 1.** Subset version on `Yset ⊆ Y`
and `ZYset ⊆ ZY` matching `\mathcal{Y} \subset \mathbb{R}^q` and
`\mathcal{Z}_{\mathcal{Y}} \subset \mathbb{R}^{\ell_y}`. -/
theorem proj_res_bound_on
    {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub)
    (Yset : Set Y) (ZYset : Set ZY)
    {LP εy : ℝ} (hLP : 0 ≤ LP)
    (hP : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hey : ∀ w ∈ Yset, ae.ey w ∈ ZYset)
    (hdy : ∀ z ∈ ZYset, ae.dy z ∈ Yset)
    (hAutoY : ∀ w ∈ Yset, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    {y : Y} (hy : y ∈ Yset) {zHat : ZY}
    (hzHat : IsObsLatentMinOn ae P (P y) ZYset zHat) :
    ‖P (ae.dy zHat) - P y‖ ≤ LP * εy := by
  have hey_mem : ae.ey y ∈ ZYset := hey y hy
  calc ‖P (ae.dy zHat) - P y‖
      ≤ ‖P ((ae.dy ∘ ae.ey) y) - P y‖ := hzHat (ae.ey y) hey_mem
    _ ≤ LP * ‖(ae.dy ∘ ae.ey) y - y‖ := hP ((ae.dy ∘ ae.ey) y) (hdy _ hey_mem) y hy
    _ ≤ LP * εy := mul_le_mul_of_nonneg_left (hAutoY y hy) hLP

/-- Restricted projection residual bound using the restricted upper constant `β_P` on `S` when
`(d_y ∘ e_y)(y) ∈ S`. -/
theorem proj_res_bound_of_mem_S
    {X Y Ysub ZX ZY : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (S : Set Y)
    {βP εy : ℝ} (hβP : 0 ≤ βP)
    (hP : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    {y : Y} (hyS : y ∈ S) (hdyeyS : (ae.dy ∘ ae.ey) y ∈ S)
    {zHat : ZY} (hzHat : IsObsLatentMin ae P (P y) zHat) :
    ‖P (ae.dy zHat) - P y‖ ≤ βP * εy := by
  calc ‖P (ae.dy zHat) - P y‖
      ≤ ‖P ((ae.dy ∘ ae.ey) y) - P y‖ := hzHat (ae.ey y)
    _ ≤ βP * ‖(ae.dy ∘ ae.ey) y - y‖ := hP ((ae.dy ∘ ae.ey) y) hdyeyS y hyS
    _ ≤ βP * εy := mul_le_mul_of_nonneg_left (hAutoY y) hβP

private lemma lsi_error_bound_of_dy_dist
    {X Y ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY)
    {Ldx LmFrom Ley εx εy γm δ C : ℝ}
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : X} {y : Y} {zHat : ZY}
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ)
    (hdy_y : ‖ae.dy zHat - y‖ ≤ C * εy) :
    ‖lsiObsRecon ae zHat - x‖ ≤ Ldx * (LmFrom * Ley * (C * εy + δ) + γm) + εx := by
  have hzy : ‖zHat - (ae.mTo ∘ ae.ex) x‖ ≤ Ley * (C * εy + δ) := by
    calc ‖zHat - (ae.mTo ∘ ae.ex) x‖
        ≤ ‖(ae.ey ∘ ae.dy) zHat - (ae.ey ∘ ae.dy) ((ae.mTo ∘ ae.ex) x)‖ :=
          hAutoRepre zHat ((ae.mTo ∘ ae.ex) x)
      _ ≤ Ley * ‖ae.dy zHat - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ :=
          hey (ae.dy zHat) ((ae.dy ∘ ae.mTo ∘ ae.ex) x)
      _ ≤ Ley * (‖ae.dy zHat - y‖ + ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ y _) hLey
      _ ≤ Ley * (C * εy + δ) :=
          mul_le_mul_of_nonneg_left (add_le_add hdy_y hδ) hLey
  have hzx : ‖ae.mFrom zHat - ae.ex x‖ ≤ LmFrom * Ley * (C * εy + δ) + γm := by
    calc ‖ae.mFrom zHat - ae.ex x‖
        ≤ ‖ae.mFrom zHat - (ae.mFrom ∘ ae.mTo) (ae.ex x)‖ +
            ‖(ae.mFrom ∘ ae.mTo) (ae.ex x) - ae.ex x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ ((ae.mFrom ∘ ae.mTo) (ae.ex x)) _
      _ ≤ LmFrom * ‖zHat - (ae.mTo ∘ ae.ex) x‖ + γm :=
          add_le_add (hmFrom zHat ((ae.mTo ∘ ae.ex) x)) (hLatentCycle (ae.ex x))
      _ ≤ LmFrom * (Ley * (C * εy + δ)) + γm := by
          gcongr
      _ = LmFrom * Ley * (C * εy + δ) + γm := by ring
  calc ‖lsiObsRecon ae zHat - x‖
      ≤ ‖ae.dx (ae.mFrom zHat) - ae.dx (ae.ex x)‖ + ‖(ae.dx ∘ ae.ex) x - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ ((ae.dx ∘ ae.ex) x) _
    _ ≤ Ldx * ‖ae.mFrom zHat - ae.ex x‖ + εx :=
        add_le_add (hdx (ae.mFrom zHat) (ae.ex x)) (hAutoX x)
    _ ≤ Ldx * (LmFrom * Ley * (C * εy + δ) + γm) + εx := by
        gcongr

/-- **Repaired Proposition 1, unconditional global-`L_P` form.**
Under all stated hypotheses of Proposition 1, without requiring
`(d_y ∘ e_y)(y) ∈ S`, the observation-latent LSI reconstruction error is bounded with factor
`L_P / α_P`:
`‖xHat - x‖ ≤ L_{d_x} * (L_{m^←} * L_{e_y} * ((L_P / α_P) * ε_y + δ) + γ_m) + ε_x`. -/
theorem lsi_error_bound_global_lip
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (S : Set Y)
    {LP αP βP Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hLP : 0 ≤ LP) (hP : ∀ w₁ w₂ : Y, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hαP : 0 < αP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : X} {y : Y} {zHat : ZY}
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S)
    (hzHat : IsObsLatentMin ae P (P y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖lsiObsRecon ae zHat - x‖ ≤
      Ldx * (LmFrom * Ley * ((LP / αP) * εy + δ) + γm) + εx := by
  have hres := proj_res_bound ae P hLP hP hAutoY hzHat
  have hlow := (hPRest (ae.dy zHat) hdyS y hyS).1
  have hdy_y : ‖ae.dy zHat - y‖ ≤ (LP / αP) * εy := by
    rw [← mul_div_right_comm]
    exact (le_div_iff₀' hαP).mpr (hlow.trans hres)
  exact lsi_error_bound_of_dy_dist ae hLdx hdx hLmFrom hmFrom hLey hey
    hAutoX hLatentCycle hAutoRepre hδ hdy_y

/-- **Repaired Proposition 1, restricted `S`-membership form.**
When `(d_y ∘ e_y)(y) ∈ S` holds in addition to `y ∈ S` and `d_y(zHat) ∈ S`, the exact printed
bound of Proposition 1 holds with `β_P / α_P`:
`‖xHat - x‖ ≤ L_{d_x} * (L_{m^←} * L_{e_y} * ((β_P / α_P) * ε_y + δ) + γ_m) + ε_x`. -/
theorem lsi_error_bound_of_mem_range
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub) (S : Set Y)
    {αP βP Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hαP : 0 < αP) (hαβ : αP ≤ βP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : X} {y : Y} {zHat : ZY}
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S) (hdyeyS : (ae.dy ∘ ae.ey) y ∈ S)
    (hzHat : IsObsLatentMin ae P (P y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖lsiObsRecon ae zHat - x‖ ≤
      Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx := by
  have hres := proj_res_bound_of_mem_S ae P S (hαP.le.trans hαβ)
    (fun w₁ hw₁ w₂ hw₂ ↦ (hPRest w₁ hw₁ w₂ hw₂).2) hAutoY hyS hdyeyS hzHat
  have hlow := (hPRest (ae.dy zHat) hdyS y hyS).1
  have hdy_y : ‖ae.dy zHat - y‖ ≤ (βP / αP) * εy := by
    rw [← mul_div_right_comm]
    exact (le_div_iff₀' hαP).mpr (hlow.trans hres)
  exact lsi_error_bound_of_dy_dist ae hLdx hdx hLmFrom hmFrom hLey hey
    hAutoX hLatentCycle hAutoRepre hδ hdy_y

private lemma lsi_error_bound_on_of_dy_dist
    {X Y ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY)
    (Xset : Set X) (Yset : Set Y) (ZXset : Set ZX) (ZYset : Set ZY)
    {Ldx LmFrom Ley εx εy γm δ C : ℝ}
    (hex_mem : ∀ t ∈ Xset, ae.ex t ∈ ZXset)
    (hmTo_mem : ∀ z ∈ ZXset, ae.mTo z ∈ ZYset)
    (hmFrom_mem : ∀ z ∈ ZYset, ae.mFrom z ∈ ZXset)
    (hdy_mem : ∀ z ∈ ZYset, ae.dy z ∈ Yset)
    (hLdx : 0 ≤ Ldx)
    (hdx : ∀ z₁ ∈ ZXset, ∀ z₂ ∈ ZXset, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom)
    (hmFrom : ∀ z₁ ∈ ZYset, ∀ z₂ ∈ ZYset, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley)
    (hey : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t ∈ Xset, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t ∈ ZXset, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ ∈ ZYset, ∀ v₂ ∈ ZYset,
      ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : X} (hx : x ∈ Xset) {y : Y} {zHat : ZY} (hzHat_mem : zHat ∈ ZYset)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ)
    (hdy_y : ‖ae.dy zHat - y‖ ≤ C * εy) :
    ‖lsiObsRecon ae zHat - x‖ ≤ Ldx * (LmFrom * Ley * (C * εy + δ) + γm) + εx := by
  have hex_x : ae.ex x ∈ ZXset := hex_mem x hx
  have hmTo_x : ae.mTo (ae.ex x) ∈ ZYset := hmTo_mem _ hex_x
  have hzy : ‖zHat - (ae.mTo ∘ ae.ex) x‖ ≤ Ley * (C * εy + δ) := by
    calc ‖zHat - (ae.mTo ∘ ae.ex) x‖
        ≤ ‖(ae.ey ∘ ae.dy) zHat - (ae.ey ∘ ae.dy) ((ae.mTo ∘ ae.ex) x)‖ :=
          hAutoRepre zHat hzHat_mem ((ae.mTo ∘ ae.ex) x) hmTo_x
      _ ≤ Ley * ‖ae.dy zHat - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ :=
          hey (ae.dy zHat) (hdy_mem zHat hzHat_mem) ((ae.dy ∘ ae.mTo ∘ ae.ex) x)
            (hdy_mem _ hmTo_x)
      _ ≤ Ley * (‖ae.dy zHat - y‖ + ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ y _) hLey
      _ ≤ Ley * (C * εy + δ) :=
          mul_le_mul_of_nonneg_left (add_le_add hdy_y hδ) hLey
  have hzx : ‖ae.mFrom zHat - ae.ex x‖ ≤ LmFrom * Ley * (C * εy + δ) + γm := by
    calc ‖ae.mFrom zHat - ae.ex x‖
        ≤ ‖ae.mFrom zHat - (ae.mFrom ∘ ae.mTo) (ae.ex x)‖ +
            ‖(ae.mFrom ∘ ae.mTo) (ae.ex x) - ae.ex x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ ((ae.mFrom ∘ ae.mTo) (ae.ex x)) _
      _ ≤ LmFrom * ‖zHat - (ae.mTo ∘ ae.ex) x‖ + γm :=
          add_le_add (hmFrom zHat hzHat_mem ((ae.mTo ∘ ae.ex) x) hmTo_x)
            (hLatentCycle (ae.ex x) hex_x)
      _ ≤ LmFrom * (Ley * (C * εy + δ)) + γm := by
          gcongr
      _ = LmFrom * Ley * (C * εy + δ) + γm := by ring
  calc ‖lsiObsRecon ae zHat - x‖
      ≤ ‖ae.dx (ae.mFrom zHat) - ae.dx (ae.ex x)‖ + ‖(ae.dx ∘ ae.ex) x - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ ((ae.dx ∘ ae.ex) x) _
    _ ≤ Ldx * ‖ae.mFrom zHat - ae.ex x‖ + εx :=
        add_le_add (hdx (ae.mFrom zHat) (hmFrom_mem zHat hzHat_mem) (ae.ex x) hex_x) (hAutoX x hx)
    _ ≤ Ldx * (LmFrom * Ley * (C * εy + δ) + γm) + εx := by
        gcongr

/-- **Subset-restricted repaired Proposition 1, global-`L_P` form.**
Applies when `\mathcal{X} \subset E_X`, `\mathcal{Y} \subset E_Y`,
`\mathcal{Z}_{\mathcal{X}} \subset E_{ZX}`, `\mathcal{Z}_{\mathcal{Y}} \subset E_{ZY}` are
proper subsets of normed spaces. -/
theorem lsi_error_bound_on_global_lip
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub)
    (Xset : Set X) (Yset : Set Y) (ZXset : Set ZX) (ZYset : Set ZY) (S : Set Y)
    {LP αP βP Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hex_mem : ∀ t ∈ Xset, ae.ex t ∈ ZXset)
    (hey_mem : ∀ w ∈ Yset, ae.ey w ∈ ZYset)
    (hmTo_mem : ∀ z ∈ ZXset, ae.mTo z ∈ ZYset)
    (hmFrom_mem : ∀ z ∈ ZYset, ae.mFrom z ∈ ZXset)
    (hdy_mem : ∀ z ∈ ZYset, ae.dy z ∈ Yset)
    (hLP : 0 ≤ LP) (hP : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w ∈ Yset, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hαP : 0 < αP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hLdx : 0 ≤ Ldx)
    (hdx : ∀ z₁ ∈ ZXset, ∀ z₂ ∈ ZXset, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom)
    (hmFrom : ∀ z₁ ∈ ZYset, ∀ z₂ ∈ ZYset, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley)
    (hey : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t ∈ Xset, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t ∈ ZXset, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ ∈ ZYset, ∀ v₂ ∈ ZYset,
      ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : X} (hx : x ∈ Xset) {y : Y} (hy : y ∈ Yset) {zHat : ZY} (hzHat_mem : zHat ∈ ZYset)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S)
    (hzHat : IsObsLatentMinOn ae P (P y) ZYset zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖lsiObsRecon ae zHat - x‖ ≤
      Ldx * (LmFrom * Ley * ((LP / αP) * εy + δ) + γm) + εx := by
  have hres := proj_res_bound_on ae P Yset ZYset hLP hP hey_mem hdy_mem hAutoY hy hzHat
  have hlow := (hPRest (ae.dy zHat) hdyS y hyS).1
  have hdy_y : ‖ae.dy zHat - y‖ ≤ (LP / αP) * εy := by
    rw [← mul_div_right_comm]
    exact (le_div_iff₀' hαP).mpr (hlow.trans hres)
  exact lsi_error_bound_on_of_dy_dist ae Xset Yset ZXset ZYset
    hex_mem hmTo_mem hmFrom_mem hdy_mem
    hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre hx hzHat_mem hδ hdy_y

/-- **Subset-restricted repaired Proposition 1, `S`-membership form.** -/
theorem lsi_error_bound_on_of_mem_range
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (P : Y → Ysub)
    (Xset : Set X) (Yset : Set Y) (ZXset : Set ZX) (ZYset : Set ZY) (S : Set Y)
    {αP βP Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hex_mem : ∀ t ∈ Xset, ae.ex t ∈ ZXset)
    (hey_mem : ∀ w ∈ Yset, ae.ey w ∈ ZYset)
    (hmTo_mem : ∀ z ∈ ZXset, ae.mTo z ∈ ZYset)
    (hmFrom_mem : ∀ z ∈ ZYset, ae.mFrom z ∈ ZXset)
    (hdy_mem : ∀ z ∈ ZYset, ae.dy z ∈ Yset)
    (hαP : 0 < αP) (hαβ : αP ≤ βP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w ∈ Yset, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hLdx : 0 ≤ Ldx)
    (hdx : ∀ z₁ ∈ ZXset, ∀ z₂ ∈ ZXset, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom)
    (hmFrom : ∀ z₁ ∈ ZYset, ∀ z₂ ∈ ZYset, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley)
    (hey : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t ∈ Xset, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t ∈ ZXset, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ ∈ ZYset, ∀ v₂ ∈ ZYset,
      ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : X} (hx : x ∈ Xset) {y : Y} (hy : y ∈ Yset) {zHat : ZY} (hzHat_mem : zHat ∈ ZYset)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S) (hdyeyS : (ae.dy ∘ ae.ey) y ∈ S)
    (hzHat : IsObsLatentMinOn ae P (P y) ZYset zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖lsiObsRecon ae zHat - x‖ ≤
      Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx := by
  have hres : ‖P (ae.dy zHat) - P y‖ ≤ βP * εy :=
    calc ‖P (ae.dy zHat) - P y‖
        ≤ ‖P ((ae.dy ∘ ae.ey) y) - P y‖ := hzHat (ae.ey y) (hey_mem y hy)
      _ ≤ βP * ‖(ae.dy ∘ ae.ey) y - y‖ := (hPRest ((ae.dy ∘ ae.ey) y) hdyeyS y hyS).2
      _ ≤ βP * εy := mul_le_mul_of_nonneg_left (hAutoY y hy) (hαP.le.trans hαβ)
  have hlow := (hPRest (ae.dy zHat) hdyS y hyS).1
  have hdy_y : ‖ae.dy zHat - y‖ ≤ (βP / αP) * εy := by
    rw [← mul_div_right_comm]
    exact (le_div_iff₀' hαP).mpr (hlow.trans hres)
  exact lsi_error_bound_on_of_dy_dist ae Xset Yset ZXset ZYset
    hex_mem hmTo_mem hmFrom_mem hdy_mem
    hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre hx hzHat_mem hδ hdy_y

private lemma actual_proj_res_bound_of_recon_bound
    {X Y Ysub : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    (A : X → Y) (P : Y → Ysub)
    {K LA B : ℝ} (hK : 0 ≤ K) (hLA : 0 ≤ LA)
    (hA : ∀ x₁ x₂ : X, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x xHat : X} {y ε : Y} (hy : y = A x + ε)
    (hP_fwd : ‖P (A xHat) - P y‖ ≤ K * ‖A xHat - y‖)
    (hRecon : ‖xHat - x‖ ≤ B) :
    ‖P (A xHat) - P y‖ ≤ K * LA * B + K * ‖ε‖ := by
  have hdiff : A xHat - y = (A xHat - A x) - ε := by
    rw [hy]; abel
  calc ‖P (A xHat) - P y‖
      ≤ K * ‖A xHat - y‖ := hP_fwd
    _ = K * ‖(A xHat - A x) - ε‖ := by rw [hdiff]
    _ ≤ K * (‖A xHat - A x‖ + ‖ε‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hK
    _ ≤ K * (LA * ‖xHat - x‖ + ‖ε‖) := by
        gcongr
        exact hA xHat x
    _ ≤ K * (LA * B + ‖ε‖) := by
        gcongr
    _ = K * LA * B + K * ‖ε‖ := by ring

/-- **Repaired Statement 2, unconditional global-`L_P` form.**
Without requiring `(d_y ∘ e_y)(y) ∈ S` or `A(xHat) ∈ S`, both outer and inner Lipschitz factors
use the global constant `L_P`:
`‖P(A(xHat)) - y_sub‖ ≤`
`L_P * L_A * (L_{d_x} * (L_{m^←} * L_{e_y} * ((L_P / α_P) * ε_y + δ) + γ_m) + ε_x) + L_P * ‖ε‖`. -/
theorem actual_proj_res_bound_global_lip
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (A : X → Y) (P : Y → Ysub) (S : Set Y)
    {LP αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hLP : 0 ≤ LP) (hP : ∀ w₁ w₂ : Y, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hαP : 0 < αP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ x₂ : X, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x : X} {y ε : Y} {zHat : ZY} (hy : y = A x + ε)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S)
    (hzHat : IsObsLatentMin ae P (P y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
      LP * LA * (Ldx * (LmFrom * Ley * ((LP / αP) * εy + δ) + γm) + εx) + LP * ‖ε‖ :=
  actual_proj_res_bound_of_recon_bound A P hLP hLA hA hy (hP _ y)
    (lsi_error_bound_global_lip ae P S hLP hP hAutoY hαP hPRest
      hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre hyS hdyS hzHat hδ)

/-- **Repaired Statement 2, inner `S`-membership form.**
When `(d_y ∘ e_y)(y) ∈ S` holds (but `A(xHat)` is not assumed in `S`), the inner ratio is
`β_P / α_P` while the outer Lipschitz constant is `L_P`. -/
theorem actual_proj_res_bound_of_autoY_mem
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (A : X → Y) (P : Y → Ysub) (S : Set Y)
    {LP αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hLP : 0 ≤ LP) (hP : ∀ w₁ w₂ : Y, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hαP : 0 < αP) (hαβ : αP ≤ βP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ x₂ : X, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x : X} {y ε : Y} {zHat : ZY} (hy : y = A x + ε)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S) (hdyeyS : (ae.dy ∘ ae.ey) y ∈ S)
    (hzHat : IsObsLatentMin ae P (P y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
      LP * LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + LP * ‖ε‖ :=
  actual_proj_res_bound_of_recon_bound A P hLP hLA hA hy (hP _ y)
    (lsi_error_bound_of_mem_range ae P S hαP hαβ hPRest hAutoY
      hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre hyS hdyS hdyeyS hzHat hδ)

/-- **Repaired Statement 2, forward `S`-membership form.**
When `A(xHat) ∈ S` holds (but `(d_y ∘ e_y)(y)` is not assumed in `S`), the outer Lipschitz
constant is `β_P` while the inner ratio is `L_P / α_P`. -/
theorem actual_proj_res_bound_of_fwd_mem
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (A : X → Y) (P : Y → Ysub) (S : Set Y)
    {LP αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hLP : 0 ≤ LP) (hP : ∀ w₁ w₂ : Y, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hαP : 0 < αP) (hαβ : αP ≤ βP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ x₂ : X, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x : X} {y ε : Y} {zHat : ZY} (hy : y = A x + ε)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S) (hAxHatS : A (lsiObsRecon ae zHat) ∈ S)
    (hzHat : IsObsLatentMin ae P (P y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
      βP * LA * (Ldx * (LmFrom * Ley * ((LP / αP) * εy + δ) + γm) + εx) + βP * ‖ε‖ :=
  actual_proj_res_bound_of_recon_bound A P (hαP.le.trans hαβ) hLA hA hy
    (hPRest (A (lsiObsRecon ae zHat)) hAxHatS y hyS).2
    (lsi_error_bound_global_lip ae P S hLP hP hAutoY hαP hPRest
      hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre hyS hdyS hzHat hδ)

/-- **Repaired Statement 2, full `S`-membership form.**
When both `(d_y ∘ e_y)(y) ∈ S` and `A(xHat) ∈ S` hold alongside `y ∈ S` and `d_y(zHat) ∈ S`,
the exact printed bound of Statement 2 holds:
`‖P(A(xHat)) - y_sub‖ ≤`
`β_P * L_A * (L_{d_x} * (L_{m^←} * L_{e_y} * ((β_P / α_P) * ε_y + δ) + γ_m) + ε_x) + β_P * ‖ε‖`. -/
theorem actual_proj_res_bound_of_mem_S
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (A : X → Y) (P : Y → Ysub) (S : Set Y)
    {αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hαP : 0 < αP) (hαβ : αP ≤ βP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w : Y, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂ : Y, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t : X, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ x₂ : X, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x : X} {y ε : Y} {zHat : ZY} (hy : y = A x + ε)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S)
    (hdyeyS : (ae.dy ∘ ae.ey) y ∈ S) (hAxHatS : A (lsiObsRecon ae zHat) ∈ S)
    (hzHat : IsObsLatentMin ae P (P y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
      βP * LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + βP * ‖ε‖ :=
  actual_proj_res_bound_of_recon_bound A P (hαP.le.trans hαβ) hLA hA hy
    (hPRest (A (lsiObsRecon ae zHat)) hAxHatS y hyS).2
    (lsi_error_bound_of_mem_range ae P S hαP hαβ hPRest hAutoY
      hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre hyS hdyS hdyeyS hzHat hδ)

/-- **Subset-restricted repaired Statement 2,
full `S`-membership form.** -/
theorem actual_proj_res_bound_on_of_mem_S
    {X Y Ysub ZX ZY : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY) (A : X → Y) (P : Y → Ysub)
    (Xset : Set X) (Yset : Set Y) (ZXset : Set ZX) (ZYset : Set ZY) (S : Set Y)
    {αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hex_mem : ∀ t ∈ Xset, ae.ex t ∈ ZXset)
    (hey_mem : ∀ w ∈ Yset, ae.ey w ∈ ZYset)
    (hmTo_mem : ∀ z ∈ ZXset, ae.mTo z ∈ ZYset)
    (hmFrom_mem : ∀ z ∈ ZYset, ae.mFrom z ∈ ZXset)
    (hdy_mem : ∀ z ∈ ZYset, ae.dy z ∈ Yset)
    (hαP : 0 < αP) (hαβ : αP ≤ βP)
    (hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖)
    (hAutoY : ∀ w ∈ Yset, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hLdx : 0 ≤ Ldx)
    (hdx : ∀ z₁ ∈ ZXset, ∀ z₂ ∈ ZXset, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom)
    (hmFrom : ∀ z₁ ∈ ZYset, ∀ z₂ ∈ ZYset, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley)
    (hey : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t ∈ Xset, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t ∈ ZXset, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ ∈ ZYset, ∀ v₂ ∈ ZYset,
      ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ ∈ Xset, ∀ x₂ ∈ Xset, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x : X} (hx : x ∈ Xset) {y : Y} (hy : y ∈ Yset) {ε : Y} (hyEq : y = A x + ε)
    {zHat : ZY} (hzHat_mem : zHat ∈ ZYset)
    (hxHat_mem : lsiObsRecon ae zHat ∈ Xset)
    (hyS : y ∈ S) (hdyS : ae.dy zHat ∈ S)
    (hdyeyS : (ae.dy ∘ ae.ey) y ∈ S) (hAxHatS : A (lsiObsRecon ae zHat) ∈ S)
    (hzHat : IsObsLatentMinOn ae P (P y) ZYset zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
      βP * LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + βP * ‖ε‖ := by
  have hβP : 0 ≤ βP := hαP.le.trans hαβ
  have hRecon := lsi_error_bound_on_of_mem_range ae P Xset Yset ZXset ZYset S
    hex_mem hey_mem hmTo_mem hmFrom_mem hdy_mem hαP hαβ hPRest hAutoY
    hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre
    hx hy hzHat_mem hyS hdyS hdyeyS hzHat hδ
  have hdiff : A (lsiObsRecon ae zHat) - y = (A (lsiObsRecon ae zHat) - A x) - ε := by
    rw [hyEq]; abel
  calc ‖P (A (lsiObsRecon ae zHat)) - P y‖
      ≤ βP * ‖A (lsiObsRecon ae zHat) - y‖ :=
        (hPRest (A (lsiObsRecon ae zHat)) hAxHatS y hyS).2
    _ = βP * ‖(A (lsiObsRecon ae zHat) - A x) - ε‖ := by rw [hdiff]
    _ ≤ βP * (‖A (lsiObsRecon ae zHat) - A x‖ + ‖ε‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβP
    _ ≤ βP * (LA * ‖lsiObsRecon ae zHat - x‖ + ‖ε‖) := by
        gcongr
        exact hA (lsiObsRecon ae zHat) hxHat_mem x hx
    _ ≤ βP * (LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + ‖ε‖) := by
        gcongr
    _ = βP * LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + βP * ‖ε‖ := by
        ring

end ErrorBounds

/-! ### 2. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witnessMap11 (t : ℝ) : ℝ :=
  t + max 0 (min (1 / 2) t)

private lemma witnessMap11_expand (a b : ℝ) :
    witnessMap11 b - witnessMap11 a =
      (b - a) + (max 0 (min (1 / 2) b) - max 0 (min (1 / 2) a)) := by
  simp only [witnessMap11]; ring

private lemma witnessMap11_bounds_of_le {a b : ℝ} (hab : a ≤ b) :
    b - a ≤ witnessMap11 b - witnessMap11 a ∧
      witnessMap11 b - witnessMap11 a ≤ 2 * (b - a) := by
  have hdiff := witnessMap11_expand a b
  simp only [max_def, min_def] at hdiff
  split_ifs at hdiff <;> constructor <;> linarith

private lemma witnessMap11_lip :
    ∀ a b : ℝ, |witnessMap11 a - witnessMap11 b| ≤ 2 * |a - b| := by
  intro a b
  rcases le_total a b with hab | hba
  · obtain ⟨_, hhi⟩ := witnessMap11_bounds_of_le hab
    rw [abs_sub_comm a b, abs_sub_comm (witnessMap11 a) (witnessMap11 b),
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (by linarith)]
    exact hhi
  · obtain ⟨_, hhi⟩ := witnessMap11_bounds_of_le hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by linarith)]
    exact hhi

private lemma witnessMap11_lower :
    ∀ a b : ℝ, |a - b| ≤ |witnessMap11 a - witnessMap11 b| := by
  intro a b
  rcases le_total a b with hab | hba
  · obtain ⟨hlo, _⟩ := witnessMap11_bounds_of_le hab
    rw [abs_sub_comm a b, abs_sub_comm (witnessMap11 a) (witnessMap11 b),
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (by linarith)]
    exact hlo
  · obtain ⟨hlo, _⟩ := witnessMap11_bounds_of_le hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by linarith)]
    exact hlo

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`.**
Constructs a nonlinear paired autoencoder (`ex, dy` nonlinear via `witnessMap11`), a
non-injective ReLU projection `P : ℝ → ℝ` with kernel `(-∞, 0]`, a non-identity forward map
`A(t) = 2t`, and `S = [0, ∞)` jointly satisfying every hypothesis of `lsi_error_bound_global_lip`
and `actual_proj_res_bound_global_lip`. -/
theorem exists_nonlinear_lsi_bound_witness :
    ∃ (ae : PairedAutoencoder
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1)))
      (x y ε zHat : EuclideanSpace ℝ (Fin 1)),
      0 ≤ (1 : ℝ) ∧
      (∀ w₁ w₂, ‖P w₁ - P w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
      (∀ w, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ 1 / 2) ∧
      (0 : ℝ) < 1 ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S,
        (1 : ℝ) * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
      (∀ z₁ z₂, ‖ae.dx z₁ - ae.dx z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
      (∀ z₁ z₂, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
      (∀ w₁ w₂, ‖ae.ey w₁ - ae.ey w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
      (∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ 1 / 2) ∧
      (∀ t, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ 0) ∧
      (∀ v₁ v₂, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖) ∧
      (∀ x₁ x₂, ‖A x₁ - A x₂‖ ≤ 2 * ‖x₁ - x₂‖) ∧
      y = A x + ε ∧ y ∈ S ∧ ae.dy zHat ∈ S ∧
      IsObsLatentMin ae P (P y) zHat ∧
      ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ 1 / 2 ∧
      ‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
        1 * 2 * (1 * (1 * 1 * ((1 / 1) * (1 / 2) + 1 / 2) + 0) + 1 / 2) + 1 * ‖ε‖ := by
  let to1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
  let ae : PairedAutoencoder
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    { ex := fun t ↦ to1 (witnessMap11 (t 0))
      dx := fun z ↦ z
      ey := fun w ↦ w
      dy := fun v ↦ to1 (witnessMap11 (v 0))
      mTo := fun z ↦ z
      mFrom := fun z ↦ z }
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun t ↦ to1 (2 * t 0)
  let P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦ to1 (max 0 (w 0))
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | 0 ≤ w 0}
  let x : EuclideanSpace ℝ (Fin 1) := to1 1
  let y : EuclideanSpace ℝ (Fin 1) := to1 (3 / 2)
  let ε : EuclideanSpace ℝ (Fin 1) := to1 (-(1 / 2))
  let zHat : EuclideanSpace ℝ (Fin 1) := to1 1
  have hnorm1 : ∀ r : ℝ, ‖to1 r‖ = |r| := fun r ↦
    norm_fin1_eq_abs (to1 r)
  have hP : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 1), ‖P w₁ - P w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    rw [one_mul]
    have h : P w₁ - P w₂ = to1 (max 0 (w₁ 0) - max 0 (w₂ 0)) := by ext i; fin_cases i; rfl
    have hw : w₁ - w₂ = to1 (w₁ 0 - w₂ 0) := by ext i; fin_cases i; rfl
    rw [h, hw, hnorm1, hnorm1]
    exact abs_max_zero_sub_max_zero_le (w₁ 0) (w₂ 0)
  have hAutoY : ∀ w : EuclideanSpace ℝ (Fin 1), ‖(ae.dy ∘ ae.ey) w - w‖ ≤ 1 / 2 := by
    intro w
    have h : (ae.dy ∘ ae.ey) w - w = to1 (max 0 (min (1 / 2) (w 0))) := by
      ext i; fin_cases i; simp [ae, to1, witnessMap11]
    rw [h, hnorm1, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)
  have hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      (1 : ℝ) * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have h1 : P w₁ = w₁ := by
      ext i; fin_cases i; simp [P, to1, max_eq_right (show 0 ≤ w₁ 0 from hw₁)]
    have h2 : P w₂ = w₂ := by
      ext i; fin_cases i; simp [P, to1, max_eq_right (show 0 ≤ w₂ 0 from hw₂)]
    rw [h1, h2, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hdx : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 1), ‖ae.dx z₁ - ae.dx z₂‖ ≤ 1 * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by rw [one_mul]
  have hmFrom : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 1),
      ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ 1 * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by rw [one_mul]
  have hey : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 1), ‖ae.ey w₁ - ae.ey w₂‖ ≤ 1 * ‖w₁ - w₂‖ :=
    fun w₁ w₂ ↦ by rw [one_mul]
  have hAutoX : ∀ t : EuclideanSpace ℝ (Fin 1), ‖(ae.dx ∘ ae.ex) t - t‖ ≤ 1 / 2 :=
    fun t ↦ hAutoY t
  have hLatentCycle : ∀ t : EuclideanSpace ℝ (Fin 1), ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ 0 := by
    intro t
    have h : (ae.mFrom ∘ ae.mTo) t - t = 0 := sub_self t
    rw [h, norm_zero]
  have hAutoRepre : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 1),
      ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖ := by
    intro v₁ v₂
    have hv : v₁ - v₂ = to1 (v₁ 0 - v₂ 0) := by ext i; fin_cases i; rfl
    have hcomp : (ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂ =
        to1 (witnessMap11 (v₁ 0) - witnessMap11 (v₂ 0)) := by
      ext i; fin_cases i; rfl
    rw [hv, hcomp, hnorm1, hnorm1]
    exact witnessMap11_lower (v₁ 0) (v₂ 0)
  have hA : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1), ‖A x₁ - A x₂‖ ≤ 2 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have ha : A x₁ - A x₂ = to1 (2 * (x₁ 0 - x₂ 0)) := by
      ext i; fin_cases i; simp [A, to1]; ring
    have hx : x₁ - x₂ = to1 (x₁ 0 - x₂ 0) := by ext i; fin_cases i; rfl
    rw [ha, hx, hnorm1, hnorm1, abs_mul, abs_of_pos (by norm_num)]
  have hyEq : y = A x + ε := by
    ext i; fin_cases i; simp [A, x, y, ε, to1]; norm_num
  have hyS : y ∈ S := by
    change 0 ≤ y 0
    simp [y, to1]
    norm_num
  have hdy_zHat : ae.dy zHat = y := by
    ext i; fin_cases i
    simp [ae, zHat, y, to1, witnessMap11]
    norm_num
  have hdyS : ae.dy zHat ∈ S := hdy_zHat ▸ hyS
  have hzHat : IsObsLatentMin ae P (P y) zHat := by
    intro zy
    rw [hdy_zHat, sub_self, norm_zero]
    exact norm_nonneg _
  have hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ 1 / 2 := by
    have hdiff : y - (ae.dy ∘ ae.mTo ∘ ae.ex) x = to1 (-(1 / 2)) := by
      ext i; fin_cases i
      simp [ae, x, y, to1, witnessMap11]
      norm_num
    rw [hdiff, hnorm1]
    norm_num
  have hbound := actual_proj_res_bound_global_lip ae A P S zero_le_one hP hAutoY zero_lt_one
    hPRest zero_le_one hdx zero_le_one hmFrom zero_le_one hey hAutoX hLatentCycle hAutoRepre
    (by norm_num) hA hyEq hyS hdyS hzHat hδ
  exact ⟨ae, A, P, S, x, y, ε, zHat, zero_le_one, hP, hAutoY, zero_lt_one, hPRest,
    hdx, hmFrom, hey, hAutoX, hLatentCycle, hAutoRepre, hA,
    hyEq, hyS, hdyS, hzHat, hδ, hbound⟩

end NonVacuityWitness

end Papers.arxiv_2601_11397
