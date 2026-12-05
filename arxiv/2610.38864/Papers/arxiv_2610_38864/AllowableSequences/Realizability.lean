module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Papers.arxiv_2610_38864.AllowableSequences.Enumeration
public import Papers.arxiv_2610_38864.Constructions.Cyclotomic

/-!
# Geometric Realizability of Table 2 Sequences and Six-Point Classification

Formalization of the geometric realizability analysis of the five canonical 6-point flip-vector
sequences and the resulting classification of planar 6-point sets without singly-determined
directions from Appendix A and Section 8 of Kalmanovich and Nivasch (*All-even sets in
$\mathbb{R}^2$ and $\mathbb{R}^3$*, `arXiv:2610.38864v1`, `AE_paper_v4.tex`, lines 886–890,
1154–1156, 1221–1288):

* **Canonical 6-point configurations (`regHexagonSet`, `regHeptagonMinusSet`)**: the regular
  hexagon $H = P_6$ and the regular heptagon minus one vertex $G = P_7 \setminus \{p_0\}$, with
  their cardinalities, non-collinearity, absence of singly-determined directions, failure of the
  all-even property, and affine inequivalence.
* **Collinearity and non-realizability (`collinear_of_realizesFlipSeqOnSet_seq0`,
  `not_realizesFlipSeqOnSet_seq1`, `not_realizesFlipSeqOnSet_seq3`)**: Sequence 0 forces all six
  points to be collinear, while Sequences 1 and 3 admit no geometric realization.
* **Unique affine realizability (`realizesFlipSeqOnSet_seq2_imp_affineEquiv_regHexagon`,
  `realizesFlipSeqOnSet_seq4_imp_affineEquiv_regHeptagonMinus`)**: Sequences 2 and 4 are realized
  precisely (up to invertible affine transformation) by $H$ and $G$, respectively.
* **Main 6-point classification (`six_noncollinear_no_singlyDetermines_affine_equiv`) and size-6
  all-even obstruction (`no_isAllEven_card_six`)**: every non-collinear 6-point planar set with no
  singly-determined direction is affinely equivalent to $G$ or $H$; consequently, no planar
  all-even set has cardinality $6$.
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry
open scoped LinearAlgebra.Projectivization

/-! ### Planar Coordinates, Affine Frames, and Flip-Step Parallelism Helpers -/

section PlanarHelpers

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] private theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp] private theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

private theorem ext_fin2 {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem eq_pt2_iff {p : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    p = pt2 a b ↔ p 0 = a ∧ p 1 = b :=
  ⟨fun h ↦ ⟨by rw [h]; rfl, by rw [h]; rfl⟩, fun ⟨h0, h1⟩ ↦ ext_fin2 h0 h1⟩

private theorem cross_eq_of_areParallelVec {u v : EuclideanSpace ℝ (Fin 2)}
    (h : AreParallelVec u v) : u 0 * v 1 = u 1 * v 0 := by
  rcases areParallelVec_iff.mp h with ⟨c, _, hc⟩
  have h0 : u 0 = c * v 0 := by simpa using congrArg (· 0) hc
  have h1 : u 1 = c * v 1 := by simpa using congrArg (· 1) hc
  rw [h0, h1]; ring

private theorem det2_ne_zero_of_not_areParallelVec {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hnp : ¬ AreParallelVec u v) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hdet; apply hnp; rw [areParallelVec_iff]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (ext_fin2 hv0 h1)
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linarith [show u 1 * v 0 = 0 by simp [hv0]])
      ).resolve_right hv1
    have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (ext_fin2 hu0 h1)
    refine ⟨u 1 / v 1, div_ne_zero hu1 hv1, ext_fin2 (by simp [hu0, hv0]) ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
  · have hu0 : u 0 ≠ 0 := fun hu0 ↦ hu (ext_fin2 hu0
      ((mul_eq_zero.mp (by linarith [show u 0 * v 1 = 0 by simp [hu0]])).resolve_right hv0))
    refine ⟨u 0 / v 0, div_ne_zero hu0 hv0, ext_fin2 ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp; linarith

private noncomputable def frameLinearEquiv (u v : EuclideanSpace ℝ (Fin 2))
    (hΔ : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z :=
    pt2 ((z 0 * v 1 - z 1 * v 0) / (u 0 * v 1 - u 1 * v 0))
      ((u 0 * z 1 - u 1 * z 0) / (u 0 * v 1 - u 1 * v 0))
  invFun w := pt2 (w 0 * u 0 + w 1 * v 0) (w 0 * u 1 + w 1 * v 1)
  left_inv z := ext_fin2
    (by simp only [pt2_zero, pt2_one]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hΔ]; ring)
    (by simp only [pt2_zero, pt2_one]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hΔ]; ring)
  right_inv w := ext_fin2
    (by simp only [pt2_zero, pt2_one]; rw [div_eq_iff hΔ]; ring)
    (by simp only [pt2_zero, pt2_one]; rw [div_eq_iff hΔ]; ring)
  map_add' x y := ext_fin2
    (by simp only [pt2_zero, PiLp.add_apply]; ring)
    (by simp only [pt2_one, PiLp.add_apply]; ring)
  map_smul' c x := ext_fin2
    (by simp only [pt2_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
    (by simp only [pt2_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Invertible planar affine transformation sending `p₀ ↦ (0, 0)`, `p₀ + u ↦ (1, 0)`, and
`p₀ + v ↦ (0, 1)` whenever `det(u, v) ≠ 0`. -/
private noncomputable def frameAffineEquiv (p₀ u v : EuclideanSpace ℝ (Fin 2))
    (hΔ : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := frameLinearEquiv u v hΔ (p - p₀)
  invFun q := p₀ + (frameLinearEquiv u v hΔ).symm q
  left_inv p := by simp
  right_inv q := by simp
  linear := frameLinearEquiv u v hΔ
  map_vadd' p x := by
    change frameLinearEquiv u v hΔ ((x + p) - p₀) =
      frameLinearEquiv u v hΔ x + frameLinearEquiv u v hΔ (p - p₀)
    rw [← map_add]; congr 1; abel

private theorem frameAffineEquiv_origin (p₀ u v : EuclideanSpace ℝ (Fin 2))
    (hΔ : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    frameAffineEquiv p₀ u v hΔ p₀ = pt2 0 0 := by
  change frameLinearEquiv u v hΔ (p₀ - p₀) = pt2 0 0
  rw [sub_self, map_zero]; exact ext_fin2 (by simp) (by simp)

private theorem frameAffineEquiv_add_smul (p₀ u v : EuclideanSpace ℝ (Fin 2))
    (hΔ : u 0 * v 1 - u 1 * v 0 ≠ 0) (s t : ℝ) :
    frameAffineEquiv p₀ u v hΔ (p₀ + s • u + t • v) = pt2 s t := by
  have hw : p₀ + s • u + t • v - p₀ = (frameLinearEquiv u v hΔ).symm (pt2 s t) := ext_fin2
    (by simp only [frameLinearEquiv, LinearEquiv.coe_symm_mk, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, pt2_zero, pt2_one]; ring)
    (by simp only [frameLinearEquiv, LinearEquiv.coe_symm_mk, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, pt2_zero, pt2_one]; ring)
  change frameLinearEquiv u v hΔ (p₀ + s • u + t • v - p₀) = pt2 s t
  rw [hw, LinearEquiv.apply_symm_apply]

private theorem frameAffineEquiv_step (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hΔ : (p₁ - p₀) 0 * (p₂ - p₁) 1 - (p₁ - p₀) 1 * (p₂ - p₁) 0 ≠ 0) :
    frameAffineEquiv p₀ (p₁ - p₀) (p₂ - p₁) hΔ p₂ = pt2 1 1 := by
  have heq : p₀ + (1 : ℝ) • (p₁ - p₀) + (1 : ℝ) • (p₂ - p₁) = p₂ := by ext i; simp
  simpa [heq] using frameAffineEquiv_add_smul p₀ (p₁ - p₀) (p₂ - p₁) hΔ 1 1

private theorem eq_origin_add_smul_of_frameAffineEquiv (p₀ u v : EuclideanSpace ℝ (Fin 2))
    (hΔ : u 0 * v 1 - u 1 * v 0 ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    p = p₀ + (frameAffineEquiv p₀ u v hΔ p 0) • u + (frameAffineEquiv p₀ u v hΔ p 1) • v := by
  apply (frameAffineEquiv p₀ u v hΔ).injective
  rw [frameAffineEquiv_add_smul]; exact eq_pt2_iff.mpr ⟨rfl, rfl⟩

private theorem areParallelVec_affineEquiv_sub
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q r s : EuclideanSpace ℝ (Fin 2)) :
    AreParallelVec (φ q - φ p) (φ s - φ r) ↔ AreParallelVec (q - p) (s - r) := by
  have h1 : φ q - φ p = φ.linear (q - p) := (φ.toAffineMap.linear_apply_vsub q p).symm
  have h2 : φ s - φ r = φ.linear (s - r) := (φ.toAffineMap.linear_apply_vsub s r).symm
  rw [h1, h2]
  exact areParallelVec_map_iff φ.linear.toLinearMap φ.linear.injective (q - p) (s - r)

private theorem cross_affine_par
    (τ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {p q r s : EuclideanSpace ℝ (Fin 2)} (hp : AreParallelVec (q - p) (s - r)) :
    (τ q - τ p) 0 * (τ s - τ r) 1 = (τ q - τ p) 1 * (τ s - τ r) 0 :=
  cross_eq_of_areParallelVec ((areParallelVec_affineEquiv_sub τ p q r s).mpr hp)

private theorem finset_map_affineEquiv_comp {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (P.map φ₁.toEquiv.toEmbedding).map φ₂.toEquiv.toEmbedding =
      P.map (φ₁.trans φ₂).toEquiv.toEmbedding := by
  ext p; simp only [Finset.mem_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv,
    AffineEquiv.trans_apply]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
    by rintro ⟨x, hx, rfl⟩; exact ⟨φ₁ x, ⟨x, hx, rfl⟩, rfl⟩⟩

private theorem image_map_trans_symm_eq {pts g : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (τ τG : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h0 : τ (pts 0) = τG (g 0)) (h1 : τ (pts 1) = τG (g 1)) (h2 : τ (pts 2) = τG (g 2))
    (h3 : τ (pts 3) = τG (g 3)) (h4 : τ (pts 4) = τG (g 4)) (h5 : τ (pts 5) = τG (g 5))
    (hg_img : Finset.univ.image g = S) :
    (Finset.univ.image pts).map (τ.trans τG.symm).toEquiv.toEmbedding = S := by
  have hpt : ∀ k : Fin 6, τ (pts k) = τG (g k) := fun k ↦ by fin_cases k <;> assumption
  ext p
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
    AffineEquiv.coe_toEquiv, AffineEquiv.trans_apply, ← hg_img]
  exact ⟨by rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by rw [hpt k, τG.symm_apply_apply]⟩,
    by rintro ⟨k, rfl⟩; exact ⟨pts k, ⟨k, rfl⟩, by rw [hpt k, τG.symm_apply_apply]⟩⟩

private theorem collinear_of_map_affineEquiv {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hcol : Collinear ℝ ((P.map φ.toEquiv.toEmbedding : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases hP : P.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hP
    rw [collinear_iff_of_mem (show φ p₀ ∈ ((P.map φ.toEquiv.toEmbedding : Finset _) : Set _) by
      simp [hp₀])] at hcol
    rcases hcol with ⟨v, hv⟩
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp₀)]
    refine ⟨φ.symm.linear v, fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := hv (φ p) (by simp [Finset.mem_coe.mp hp])
    refine ⟨r, φ.injective ?_⟩
    rw [AffineEquiv.map_vadd, LinearEquiv.map_smul]
    simpa [φ.linear.apply_symm_apply v] using hr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.coe_empty]
    exact collinear_empty ℝ (EuclideanSpace ℝ (Fin 2))

private def idxAt6 (seq : FlipSeq) (s i : ℕ) : Fin 6 :=
  ⟨(applyFlipSeq (initialPermList 6) (seq.take s))[i]! % 6, Nat.mod_lt _ (by decide)⟩

private def sameStepOk (seq : FlipSeq) (s : ℕ) (lr₁ lr₂ : BlockInterval)
    (i₁ j₁ i₂ j₂ : ℕ) (a b c d : Fin 6) : Bool :=
  decide (s < seq.length ∧ lr₁ ∈ seq[s]! ∧ lr₂ ∈ seq[s]! ∧
    lr₁.1 ≤ i₁ ∧ j₁ ≤ lr₁.2 ∧ i₁ < j₁ ∧ j₁ < 6 ∧
    lr₂.1 ≤ i₂ ∧ j₂ ≤ lr₂.2 ∧ i₂ < j₂ ∧ j₂ < 6 ∧
    idxAt6 seq s i₁ = a ∧ idxAt6 seq s j₁ = b ∧
    idxAt6 seq s i₂ = c ∧ idxAt6 seq s j₂ = d ∧ a ≠ b ∧ c ≠ d)

private def diffStepOk (seq : FlipSeq) (s₁ s₂ : ℕ) (lr₁ lr₂ : BlockInterval)
    (i₁ j₁ i₂ j₂ : ℕ) (a b c d : Fin 6) : Bool :=
  decide (s₁ < seq.length ∧ s₂ < seq.length ∧ s₁ ≠ s₂ ∧
    lr₁ ∈ seq[s₁]! ∧ lr₂ ∈ seq[s₂]! ∧
    lr₁.1 ≤ i₁ ∧ j₁ ≤ lr₁.2 ∧ i₁ < j₁ ∧ j₁ < 6 ∧
    lr₂.1 ≤ i₂ ∧ j₂ ≤ lr₂.2 ∧ i₂ < j₂ ∧ j₂ < 6 ∧
    idxAt6 seq s₁ i₁ = a ∧ idxAt6 seq s₁ j₁ = b ∧
    idxAt6 seq s₂ i₂ = c ∧ idxAt6 seq s₂ j₂ = d ∧ a ≠ b ∧ c ≠ d)

private theorem permAt6_idx_eq {seq : FlipSeq} {s i : ℕ} (hn : 0 < 6) {a : Fin 6}
    (h : idxAt6 seq s i = a) :
    (⟨(permAtSeqStep 6 seq s)[i]! % 6, Nat.mod_lt _ hn⟩ : Fin 6) = a := by
  simpa [permAtSeqStep_def, idxAt6] using h

private theorem step_par {seq : FlipSeq} {pts : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hreal : IsGeometricRealization 6 seq pts)
    (s : ℕ) (lr₁ lr₂ : BlockInterval) (i₁ j₁ i₂ j₂ : ℕ) (a b c d : Fin 6)
    (hok : sameStepOk seq s lr₁ lr₂ i₁ j₁ i₂ j₂ a b c d = true) :
    AreParallelVec (pts b - pts a) (pts d - pts c) := by
  simp only [sameStepOk, decide_eq_true_eq] at hok
  rcases hok with ⟨hs, hlr₁, hlr₂, hi₁, hj₁, hij₁, hn₁, hi₂, hj₂, hij₂, hn₂,
    ha, hb, hc, hd, hab, hcd⟩
  have h1 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₁) ha
  have h2 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₁) hb
  have h3 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₂) hc
  have h4 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₂) hd
  have hpar := hreal.areParallelVec_of_blocks ⟨s, hs⟩ hlr₁ hlr₂ hi₁ hj₁ hij₁ hn₁ hi₂ hj₂ hij₂ hn₂
    (by rw [h1, h2]; exact hab) (by rw [h3, h4]; exact hcd)
  rwa [h1, h2, h3, h4] at hpar

private theorem step_npar {seq : FlipSeq} {pts : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hreal : IsGeometricRealization 6 seq pts)
    (s₁ s₂ : ℕ) (lr₁ lr₂ : BlockInterval) (i₁ j₁ i₂ j₂ : ℕ) (a b c d : Fin 6)
    (hok : diffStepOk seq s₁ s₂ lr₁ lr₂ i₁ j₁ i₂ j₂ a b c d = true) :
    ¬ AreParallelVec (pts b - pts a) (pts d - pts c) := by
  simp only [diffStepOk, decide_eq_true_eq] at hok
  rcases hok with ⟨hs₁, hs₂, hne_s, hlr₁, hlr₂, hi₁, hj₁, hij₁, hn₁, hi₂, hj₂, hij₂, hn₂,
    ha, hb, hc, hd, hab, hcd⟩
  have h1 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₁) ha
  have h2 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₁) hb
  have h3 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₂) hc
  have h4 := permAt6_idx_eq (Nat.zero_lt_of_lt hn₂) hd
  have hnpar := hreal.not_areParallelVec_of_ne_step (s₁ := ⟨s₁, hs₁⟩) (s₂ := ⟨s₂, hs₂⟩)
    (fun h ↦ hne_s (Fin.ext_iff.mp h)) hlr₁ hlr₂ hi₁ hj₁ hij₁ hn₁ hi₂ hj₂ hij₂ hn₂
    (by rw [h1, h2]; exact hab) (by rw [h3, h4]; exact hcd)
  rwa [h1, h2, h3, h4] at hnpar

private theorem table2Seqs_eq : table2Seqs = [seq0, seq1, seq2, seq3, seq4] := rfl

private theorem mem_table2Seqs_iff {seq : FlipSeq} :
    seq ∈ table2Seqs ↔ seq = seq0 ∨ seq = seq1 ∨ seq = seq2 ∨ seq = seq3 ∨ seq = seq4 := by
  rw [table2Seqs_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

end PlanarHelpers

/-! ### Canonical Six-Point Configurations: Regular Hexagon and Heptagon Minus a Vertex -/

section CanonicalSixPointSets

/-- The planar vertex set $H = P_6 = \{(\cos(\pi i / 3), \sin(\pi i / 3)) \mid 0 \le i < 6\}$ of
the regular hexagon. -/
noncomputable def regHexagonSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  regGon 6

/-- Definitional unfolding of `regHexagonSet`. -/
theorem regHexagonSet_def : regHexagonSet = regGon 6 := by
  rfl

/-- `regHexagonSet` has cardinality $6$. -/
@[simp]
theorem card_regHexagonSet : regHexagonSet.card = 6 := by
  rw [regHexagonSet_def, regGon_eq_cycSet_univ, card_cycSet]
  decide

/-- The regular hexagon $H$ is non-collinear. -/
theorem noncollinear_regHexagonSet :
    ¬ Collinear ℝ (regHexagonSet : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  refine regGonPt_noncollinear_three (n := 6) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) (hcol.subset ?_)
  rintro _ (rfl | rfl | rfl) <;>
    simp [regHexagonSet_def, cycSet_def]

/-- The planar 6-point set $G = P_7 \setminus \{p_0\} =
\{(\cos(2\pi i / 7), \sin(2\pi i / 7)) \mid 1 \le i \le 6\}$ of vertices of a regular heptagon
with one vertex removed. -/
noncomputable def regHeptagonMinusSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  cycSet 7 ((Finset.univ : Finset (ZMod 7)).erase 0)

/-- Definitional unfolding of `regHeptagonMinusSet`. -/
theorem regHeptagonMinusSet_def :
    regHeptagonMinusSet = cycSet 7 ((Finset.univ : Finset (ZMod 7)).erase 0) := by
  rfl

/-- Representation of `regHeptagonMinusSet` as the image of $\{1, \ldots, 6\}$. -/
theorem regHeptagonMinusSet_eq_image_Icc :
    regHeptagonMinusSet = (Finset.Icc (1 : ℕ) 6).image (fun i : ℕ ↦ regGonPt 7 i) := by
  have hS : ((Finset.univ : Finset (ZMod 7)).erase 0) =
      (Finset.Icc (1 : ℕ) 6).image (fun i : ℕ ↦ (i : ZMod 7)) := by
    decide
  rw [regHeptagonMinusSet_def, cycSet_def, hS, Finset.image_image]
  rfl

/-- `regHeptagonMinusSet` has cardinality $6$. -/
@[simp]
theorem card_regHeptagonMinusSet : regHeptagonMinusSet.card = 6 := by
  rw [regHeptagonMinusSet_def, card_cycSet]
  decide

/-- The set $G = P_7 \setminus \{p_0\}$ is non-collinear. -/
theorem noncollinear_regHeptagonMinusSet :
    ¬ Collinear ℝ (regHeptagonMinusSet : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  refine regGonPt_noncollinear_three (n := 7) (i := 1) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) (hcol.subset ?_)
  rintro _ (rfl | rfl | rfl) <;>
    (rw [regHeptagonMinusSet_def, cycSet_def, Finset.coe_image]
     exact ⟨_, by decide, rfl⟩)

private theorem not_singlyDetermines_cycSet_of_other_pair {n : ℕ} [NeZero n]
    {S : Finset (ZMod n)}
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ k ∈ S, ∃ l ∈ S, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ k + l = i + j)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ SinglyDetermines (cycSet n S) ℓ := by
  intro hs
  rw [singlyDetermines_iff] at hs
  rcases hs with ⟨p, hp, q, hq, hpq, rfl, huniq⟩
  rw [cycSet_def] at hp hq
  rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
  have hij : i ≠ j := fun h ↦ hpq (congrArg (regGonPt n) h)
  obtain ⟨k, hk, l, hl, hkl, hki, hkj, hsum⟩ := hpair i hi j hj hij
  have hpq' : regGonPt n k ≠ regGonPt n l := fun h ↦ hkl (regGonPt_injective h)
  have hmk : Projectivization.mk ℝ (regGonPt n l - regGonPt n k) (sub_ne_zero.mpr hpq'.symm) =
      Projectivization.mk ℝ (regGonPt n j - regGonPt n i) (sub_ne_zero.mpr hpq.symm) :=
    (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mpr
      ((areParallelVec_regGonPt_sub_iff hkl hij).mpr hsum)
  have heq := huniq (regGonPt n k) (by rw [cycSet_def]; exact Finset.mem_image_of_mem _ hk)
    (regGonPt n l) (by rw [cycSet_def]; exact Finset.mem_image_of_mem _ hl) hpq' hmk
  rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hki (regGonPt_injective h1)
  · exact hkj (regGonPt_injective h2)

/-- No direction is singly determined by `regHexagonSet`. -/
theorem not_singlyDetermines_regHexagonSet (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ SinglyDetermines regHexagonSet ℓ := by
  rw [regHexagonSet_def, regGon_eq_cycSet_univ]
  exact not_singlyDetermines_cycSet_of_other_pair (by decide) ℓ

/-- No direction is singly determined by `regHeptagonMinusSet`. -/
theorem not_singlyDetermines_regHeptagonMinusSet (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ SinglyDetermines regHeptagonMinusSet ℓ := by
  rw [regHeptagonMinusSet_def]
  exact not_singlyDetermines_cycSet_of_other_pair (by decide) ℓ

/-- The regular hexagon `regHexagonSet` is not all-even. -/
theorem not_isAllEven_regHexagonSet : ¬ IsAllEven regHexagonSet := by
  rw [regHexagonSet_def, regGon_eq_cycSet_univ,
    isAllEven_cycSet_iff (by omega) (by decide) (by decide)]
  intro hall
  have h1 := hall 1
  revert h1
  decide

/-- The set `regHeptagonMinusSet` ($P_7 \setminus \{p_0\}$) is not all-even. -/
theorem not_isAllEven_regHeptagonMinusSet : ¬ IsAllEven regHeptagonMinusSet := by
  rw [regHeptagonMinusSet_def, isAllEven_cycSet_iff (by omega) (by decide) (by decide)]
  intro hall
  have h0 := hall 0
  revert h0
  decide

/-- No invertible planar affine transformation maps `regHexagonSet` to `regHeptagonMinusSet`:
`regHexagonSet` has two non-parallel directions each partitioning its 6 points into three parallel
secants, whereas in `regHeptagonMinusSet` any partition into three parallel secants forces the
index sum $3 d \equiv 1 + 2 + 3 + 4 + 5 + 6 \equiv 0 \pmod 7$, hence a unique direction $d = 0$. -/
private theorem not_affineEquiv_regHexagon_regHeptagonMinus
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    regHexagonSet.map φ.toEquiv.toEmbedding ≠ regHeptagonMinusSet := by
  intro heq
  set S₇ : Finset (ZMod 7) := (Finset.univ : Finset (ZMod 7)).erase 0
  have hthree_dir : ∀ x : Fin 6 → EuclideanSpace ℝ (Fin 2),
      Function.Injective x →
      (∀ k : Fin 6, x k ∈ regHeptagonMinusSet) →
      AreParallelVec (x 1 - x 0) (x 3 - x 2) →
      AreParallelVec (x 1 - x 0) (x 5 - x 4) →
      ∃ i₀ j₀ : ZMod 7, i₀ ≠ j₀ ∧ x 0 = regGonPt 7 i₀ ∧ x 1 = regGonPt 7 j₀ ∧ i₀ + j₀ = 0 := by
    intro x hxin hxmem hp1 hp2
    have hex : ∀ k : Fin 6, ∃ idx ∈ S₇, regGonPt 7 idx = x k := fun k ↦ by
      have hk := hxmem k
      rw [regHeptagonMinusSet_def, cycSet_def] at hk
      exact Finset.mem_image.mp hk
    choose idx hidx_mem hidx_eq using hex
    have hidx_inj : Function.Injective idx := fun a b hab ↦
      hxin (by rw [← hidx_eq a, ← hidx_eq b, hab])
    have himg_sub : Finset.univ.image idx ⊆ S₇ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact hidx_mem k
    have himg_eq : Finset.univ.image idx = S₇ :=
      Finset.eq_of_subset_of_card_le himg_sub (by
        rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
        decide)
    have hsum_zero : ∑ k : Fin 6, idx k = 0 := by
      have h1 : ∑ z ∈ Finset.univ.image idx, z = ∑ z ∈ S₇, z := by rw [himg_eq]
      rw [Finset.sum_image (fun a _ b _ h ↦ hidx_inj h)] at h1
      have hS₇_sum : ∑ z ∈ S₇, z = 0 := by decide
      exact h1.trans hS₇_sum
    have hpar12 : idx 0 + idx 1 = idx 2 + idx 3 := by
      apply (areParallelVec_regGonPt_sub_iff (hidx_inj.ne (by decide))
        (hidx_inj.ne (by decide))).mp
      rwa [hidx_eq 0, hidx_eq 1, hidx_eq 2, hidx_eq 3]
    have hpar13 : idx 0 + idx 1 = idx 4 + idx 5 := by
      apply (areParallelVec_regGonPt_sub_iff (hidx_inj.ne (by decide))
        (hidx_inj.ne (by decide))).mp
      rwa [hidx_eq 0, hidx_eq 1, hidx_eq 4, hidx_eq 5]
    rw [Fin.sum_univ_six] at hsum_zero
    have h3 : (3 : ZMod 7) * (idx 0 + idx 1) = 0 := by
      linear_combination hsum_zero + hpar12 + hpar13
    have h01 : idx 0 + idx 1 = 0 := by
      calc idx 0 + idx 1 = ((5 : ZMod 7) * 3) * (idx 0 + idx 1) := by
            rw [show (5 : ZMod 7) * 3 = 1 by decide, one_mul]
        _ = (5 : ZMod 7) * ((3 : ZMod 7) * (idx 0 + idx 1)) := by ring
        _ = 0 := by rw [h3, mul_zero]
    exact ⟨idx 0, idx 1, hidx_inj.ne (by decide), (hidx_eq 0).symm, (hidx_eq 1).symm, h01⟩
  let fx : Fin 6 → ZMod 6 := ![0, 1, 2, 5, 3, 4]
  let fy : Fin 6 → ZMod 6 := ![0, 3, 1, 2, 4, 5]
  let x : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ φ (regGonPt 6 (fx k))
  let y : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ φ (regGonPt 6 (fy k))
  have hmem6 : ∀ i : ZMod 6, φ (regGonPt 6 i) ∈ regHeptagonMinusSet := fun i ↦ by
    rw [← heq]
    exact Finset.mem_map.mpr ⟨regGonPt 6 i, by simp [regHexagonSet_def, cycSet_def], rfl⟩
  obtain ⟨ix₀, jx₀, hjx, hx0, hx1, hsum_x⟩ :=
    hthree_dir x (φ.injective.comp (regGonPt_injective.comp (by decide))) (fun k ↦ hmem6 (fx k))
      ((areParallelVec_affineEquiv_sub φ _ _ _ _).mpr
        ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide)))
      ((areParallelVec_affineEquiv_sub φ _ _ _ _).mpr
        ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide)))
  obtain ⟨iy₀, jy₀, hjy, hy0, hy1, hsum_y⟩ :=
    hthree_dir y (φ.injective.comp (regGonPt_injective.comp (by decide))) (fun k ↦ hmem6 (fy k))
      ((areParallelVec_affineEquiv_sub φ _ _ _ _).mpr
        ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide)))
      ((areParallelVec_affineEquiv_sub φ _ _ _ _).mpr
        ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide)))
  have hxy_par : AreParallelVec (x 1 - x 0) (y 1 - y 0) := by
    rw [hx0, hx1, hy0, hy1]
    exact (areParallelVec_regGonPt_sub_iff hjx hjy).mpr (hsum_x.trans hsum_y.symm)
  rw [areParallelVec_affineEquiv_sub φ] at hxy_par
  exact absurd ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mp hxy_par) (by decide)

end CanonicalSixPointSets

/-! ### Sequence 0 Collinearity and Non-Realizability of Sequences 1 and 3 -/

section Seq0Seq1Seq3

/-- Any finite planar set realizing `seq0 = [[(0, 5)]]` on 6 points is collinear. -/
theorem collinear_of_realizesFlipSeqOnSet_seq0 {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hreal : RealizesFlipSeqOnSet P 6 seq0) :
    Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases realizesFlipSeqOnSet_iff P 6 seq0 |>.mp hreal with ⟨pts, hgeom, rfl⟩
  rcases isGeometricRealization_iff 6 seq0 pts |>.mp hgeom with ⟨_, α, _, _, _, _, hstep⟩
  set θ := α ⟨0, by decide⟩
  have hrotX_eq : ∀ j : Fin 6, rotX θ (pts j) = rotX θ (pts 0) := fun j ↦ by
    by_cases hj0 : j.1 = 0
    · rw [(Fin.ext hj0 : j = 0)]
    · have hs := (hstep ⟨0, by decide⟩ 0 j.1 (Nat.pos_of_ne_zero hj0) j.2).1.mpr
        ⟨(0, 5), by decide, Nat.zero_le _, by omega⟩
      have h0 : (⟨(permAtSeqStep 6 seq0 0)[0]! % 6, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :
          Fin 6) = 0 := by ext; simp only [permAtSeqStep_def]; decide
      have hj : (⟨(permAtSeqStep 6 seq0 0)[j.1]! % 6, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :
          Fin 6) = j := by ext; simp only [permAtSeqStep_def]; fin_cases j <;> decide
      rw [h0, hj] at hs; exact hs.symm
  rw [collinear_iff_of_mem (show pts 0 ∈ ((Finset.univ.image pts : Finset _) : Set _) by simp)]
  refine ⟨(rotEquiv θ).symm (pt2 0 1), fun p hp ↦ ?_⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
  rcases hp with ⟨j, rfl⟩
  refine ⟨rotY θ (pts j - pts 0), ?_⟩
  have hrot : rotEquiv θ (pts j - pts 0) = (rotY θ (pts j - pts 0)) • pt2 0 1 := ext_fin2
    (by rw [rotEquiv_apply_zero, rotX_sub, hrotX_eq j, sub_self]; simp)
    (by rw [rotEquiv_apply_one]; simp)
  have hsub : pts j - pts 0 = (rotY θ (pts j - pts 0)) • (rotEquiv θ).symm (pt2 0 1) := by
    simpa [map_smul] using congrArg (rotEquiv θ).symm hrot
  rw [vadd_eq_add, ← hsub, sub_add_cancel]

/-- No planar 6-point tuple geometrically realizes `seq1`. -/
theorem not_isGeometricRealization_seq1 {pts : Fin 6 → EuclideanSpace ℝ (Fin 2)} :
    ¬ IsGeometricRealization 6 seq1 pts := by
  intro hreal
  have hinj := hreal.injective
  have hnpar_bd_ed : ¬ AreParallelVec (pts 1 - pts 3) (pts 4 - pts 3) := fun hp ↦
    step_npar hreal 2 5 (0, 1) (0, 2) 0 1 0 1 1 3 3 4 (by decide)
      ((areParallelVec_iff.mpr ⟨-1, by norm_num, by ext i; simp⟩).trans hp)
  have hΔ : (pts 1 - pts 3) 0 * (pts 4 - pts 3) 1 - (pts 1 - pts 3) 1 * (pts 4 - pts 3) 0 ≠ 0 :=
    det2_ne_zero_of_not_areParallelVec (sub_ne_zero.mpr (hinj.ne (by decide)))
      (sub_ne_zero.mpr (hinj.ne (by decide))) hnpar_bd_ed
  set τ := frameAffineEquiv (pts 3) (pts 1 - pts 3) (pts 4 - pts 3) hΔ
  have hD : τ (pts 3) = pt2 0 0 := frameAffineEquiv_origin _ _ _ hΔ
  have hB : τ (pts 1) = pt2 1 0 := by
    simpa using frameAffineEquiv_add_smul (pts 3) (pts 1 - pts 3) (pts 4 - pts 3) hΔ 1 0
  have hE : τ (pts 4) = pt2 0 1 := by
    simpa using frameAffineEquiv_add_smul (pts 3) (pts 1 - pts 3) (pts 4 - pts 3) hΔ 0 1
  set x : ℝ := τ (pts 0) 0
  set y : ℝ := τ (pts 5) 1
  have hF0 : τ (pts 5) 0 = 0 := by
    have hc := cross_affine_par τ (step_par hreal 5 (0, 2) (0, 2) 0 1 0 2 3 4 3 5 (by decide))
    rw [hD, hE] at hc; simp at hc; linarith
  have hC0 : τ (pts 2) 0 = 1 := by
    have hc := cross_affine_par τ (step_par hreal 5 (0, 2) (3, 4) 0 1 3 4 3 4 1 2 (by decide))
    rw [hD, hE, hB] at hc; simp at hc; linarith
  have hA1 : τ (pts 0) 1 = 1 := by
    have hc := cross_affine_par τ (step_par hreal 2 (0, 1) (2, 3) 0 1 2 3 1 3 0 4 (by decide))
    rw [hD, hB, hE] at hc; simp at hc; linarith
  have hC1 : τ (pts 2) 1 = y := by
    have hc := cross_affine_par τ (step_par hreal 2 (0, 1) (4, 5) 0 1 4 5 1 3 2 5 (by decide))
    rw [hD, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hC0, hF0] at hc; linarith
  have heq_s3 : x = y - 1 := by
    have hc := cross_affine_par τ (step_par hreal 3 (1, 2) (3, 4) 1 2 3 4 1 4 0 5 (by decide))
    rw [hB, hE] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hF0, hA1] at hc; linarith
  have heq_s1 : x * (y - 1) = 1 := by
    have hc := cross_affine_par τ (step_par hreal 1 (1, 2) (3, 4) 1 2 3 4 0 3 2 4 (by decide))
    rw [hD, hE] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hC0, hC1, hA1] at hc; linarith
  have hx_sq : (x - 1) * (x + 1) = 0 := by rw [← heq_s3] at heq_s1; linear_combination heq_s1
  rcases mul_eq_zero.mp hx_sq with hx1 | hxm1
  · have hA0 : τ (pts 0) 0 = 1 := by linarith
    have hy_val : y = 2 := by linarith
    have hpar_ab_bc : AreParallelVec (τ (pts 1) - τ (pts 0)) (τ (pts 2) - τ (pts 1)) :=
      areParallelVec_iff.mpr ⟨-1 / 2, by norm_num, ext_fin2 (by simp [hB, hC0, hA0])
        (by simp [hB, hA1, hC1, hy_val])⟩
    exact step_npar hreal 0 5 (0, 1) (3, 4) 0 1 3 4 0 1 1 2 (by decide)
      ((areParallelVec_affineEquiv_sub τ _ _ _ _).mp hpar_ab_bc)
  · exact absurd (τ.injective (by rw [hD]; exact eq_pt2_iff.mpr ⟨hF0, by linarith⟩))
      (hinj.ne (by decide) : pts 5 ≠ pts 3)

/-- No finite planar set realizes `seq1` on 6 points. -/
theorem not_realizesFlipSeqOnSet_seq1 {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    ¬ RealizesFlipSeqOnSet P 6 seq1 :=
  fun h ↦ let ⟨_, hgeom, _⟩ := (realizesFlipSeqOnSet_iff P 6 seq1).mp h
    not_isGeometricRealization_seq1 hgeom

/-- No planar 6-point tuple geometrically realizes `seq3`. -/
theorem not_isGeometricRealization_seq3 {pts : Fin 6 → EuclideanSpace ℝ (Fin 2)} :
    ¬ IsGeometricRealization 6 seq3 pts := by
  intro hreal
  have hinj := hreal.injective
  have hΔ : (pts 1 - pts 0) 0 * (pts 2 - pts 1) 1 - (pts 1 - pts 0) 1 * (pts 2 - pts 1) 0 ≠ 0 :=
    det2_ne_zero_of_not_areParallelVec (sub_ne_zero.mpr (hinj.ne (by decide)))
      (sub_ne_zero.mpr (hinj.ne (by decide)))
      (step_npar hreal 6 0 (4, 5) (1, 3) 4 5 1 2 0 1 1 2 (by decide))
  set τ := frameAffineEquiv (pts 0) (pts 1 - pts 0) (pts 2 - pts 1) hΔ
  have hA : τ (pts 0) = pt2 0 0 := frameAffineEquiv_origin _ _ _ hΔ
  have hB : τ (pts 1) = pt2 1 0 := by
    simpa using frameAffineEquiv_add_smul (pts 0) (pts 1 - pts 0) (pts 2 - pts 1) hΔ 1 0
  have hC : τ (pts 2) = pt2 1 1 := frameAffineEquiv_step _ _ _ hΔ
  set x : ℝ := τ (pts 4) 0
  set y : ℝ := τ (pts 3) 1
  set z : ℝ := τ (pts 4) 1
  have hD0 : τ (pts 3) 0 = 1 := by
    have hc := cross_affine_par τ (step_par hreal 0 (1, 3) (1, 3) 1 2 1 3 1 2 1 3 (by decide))
    rw [hB, hC] at hc; simp at hc; linarith
  have hy_ne_zero : y ≠ 0 := fun hy0 ↦
    absurd (τ.injective (by rw [hB]; exact eq_pt2_iff.mpr ⟨hD0, hy0⟩))
      (hinj.ne (by decide) : pts 3 ≠ pts 1)
  have hy_ne_one : y ≠ 1 := fun hy1 ↦
    absurd (τ.injective (by rw [hC]; exact eq_pt2_iff.mpr ⟨hD0, hy1⟩))
      (hinj.ne (by decide) : pts 3 ≠ pts 2)
  have hF1 : τ (pts 5) 1 = z := by
    have hc := cross_affine_par τ (step_par hreal 6 (0, 1) (4, 5) 0 1 4 5 4 5 0 1 (by decide))
    rw [hA, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one] at hc; linarith
  have hF0 : τ (pts 5) 0 = z - y + 1 := by
    have hc := cross_affine_par τ (step_par hreal 5 (1, 2) (3, 4) 1 2 3 4 3 5 0 2 (by decide))
    rw [hA, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD0, hF1] at hc; linarith
  have eq1 : y * (x - 1) = z := by
    have hc := cross_affine_par τ (step_par hreal 1 (0, 1) (3, 4) 0 1 3 4 0 3 1 4 (by decide))
    rw [hA, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD0] at hc; linarith
  have eq2 : (z - 1) * (z - y) = z * (x - 1) := by
    have hc := cross_affine_par τ (step_par hreal 2 (2, 3) (4, 5) 2 3 4 5 2 4 1 5 (by decide))
    rw [hC, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hF0, hF1] at hc; linarith
  have eq3 : z * (z - y) = (z - 1) * x := by
    have hc := cross_affine_par τ (step_par hreal 3 (1, 2) (3, 4) 1 2 3 4 0 4 2 5 (by decide))
    rw [hA, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hF0, hF1] at hc; linarith
  have eq4 : (z - y) * (z - y + 1) = z * (x - 1) := by
    have hc := cross_affine_par τ (step_par hreal 4 (0, 1) (2, 3) 0 1 2 3 3 4 0 5 (by decide))
    rw [hA] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD0, hF0, hF1] at hc; linarith
  have hfac : (2 - y) * (z - y) = 0 := by linear_combination eq4 - eq2
  rcases mul_eq_zero.mp hfac with hy2 | hzy
  · have hy : y = 2 := by linarith
    rw [hy] at eq1 eq2 eq3
    have hq1 : z ^ 2 - 6 * z + 4 = 0 := by nlinarith
    have hq2 : z ^ 2 - 5 * z + 2 = 0 := by nlinarith
    have hz : z = 2 := by linarith
    rw [hz] at hq1; norm_num at hq1
  · have hz : z = y := by linarith
    rw [hz] at eq1 eq3
    have hx : x = 0 := (mul_eq_zero.mp (show (y - 1) * x = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hy_ne_one)
    rw [hx] at eq1; exact hy_ne_zero (by linarith)

/-- No finite planar set realizes `seq3` on 6 points. -/
theorem not_realizesFlipSeqOnSet_seq3 {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    ¬ RealizesFlipSeqOnSet P 6 seq3 :=
  fun h ↦ let ⟨_, hgeom, _⟩ := (realizesFlipSeqOnSet_iff P 6 seq3).mp h
    not_isGeometricRealization_seq3 hgeom

end Seq0Seq1Seq3

/-! ### Sequences 2 and 4: Unique Realizability by $H$ and $G$ -/

section Seq2AndSeq4

/-- Algebraic uniqueness of normalized coordinates for Sequence 2: any 6 distinct planar points
satisfying the non-collinearity of `(q₀, q₁, q₂)` and the six secant parallelisms of `seq2` map
under the canonical affine frame `q₀ ↦ (0, 0), q₁ ↦ (1, 0), q₂ ↦ (1, 1)` to
`((0, 0), (1, 0), (1, 1), (3, 1), (3, 2), (4, 2))`. -/
private theorem seq2_normalized_coords {q : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective q)
    (hnpar : ¬ AreParallelVec (q 1 - q 0) (q 2 - q 1))
    (hp_cd_ab : AreParallelVec (q 3 - q 2) (q 1 - q 0))
    (hp_bc_de : AreParallelVec (q 2 - q 1) (q 4 - q 3))
    (hp_ac_be : AreParallelVec (q 2 - q 0) (q 4 - q 1))
    (hp_ef_ab : AreParallelVec (q 5 - q 4) (q 1 - q 0))
    (hp_ac_df : AreParallelVec (q 2 - q 0) (q 5 - q 3))
    (hp_ae_bf : AreParallelVec (q 4 - q 0) (q 5 - q 1)) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      τ (q 0) = pt2 0 0 ∧ τ (q 1) = pt2 1 0 ∧ τ (q 2) = pt2 1 1 ∧
      τ (q 3) = pt2 3 1 ∧ τ (q 4) = pt2 3 2 ∧ τ (q 5) = pt2 4 2 := by
  have hΔ : (q 1 - q 0) 0 * (q 2 - q 1) 1 - (q 1 - q 0) 1 * (q 2 - q 1) 0 ≠ 0 :=
    det2_ne_zero_of_not_areParallelVec (sub_ne_zero.mpr (hinj.ne (by decide)))
      (sub_ne_zero.mpr (hinj.ne (by decide))) hnpar
  set τ := frameAffineEquiv (q 0) (q 1 - q 0) (q 2 - q 1) hΔ
  have hA : τ (q 0) = pt2 0 0 := frameAffineEquiv_origin _ _ _ hΔ
  have hB : τ (q 1) = pt2 1 0 := by
    simpa using frameAffineEquiv_add_smul (q 0) (q 1 - q 0) (q 2 - q 1) hΔ 1 0
  have hC : τ (q 2) = pt2 1 1 := frameAffineEquiv_step _ _ _ hΔ
  set x : ℝ := τ (q 3) 0
  have hD1 : τ (q 3) 1 = 1 := by
    have hc := cross_affine_par τ hp_cd_ab; rw [hA, hB, hC] at hc; simp at hc; linarith
  have hx_ne : x ≠ 1 := fun hx1 ↦
    absurd (τ.injective (by rw [hC]; exact eq_pt2_iff.mpr ⟨hx1, hD1⟩))
      (hinj.ne (by decide) : q 3 ≠ q 2)
  have hE0 : τ (q 4) 0 = x := by
    have hc := cross_affine_par τ hp_bc_de
    rw [hB, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD1] at hc; linarith
  have hE1 : τ (q 4) 1 = x - 1 := by
    have hc := cross_affine_par τ hp_ac_be
    rw [hA, hB, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hE0] at hc; linarith
  have hF1 : τ (q 5) 1 = x - 1 := by
    have hc := cross_affine_par τ hp_ef_ab
    rw [hA, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hE1] at hc; linarith
  have hF0 : τ (q 5) 0 = 2 * x - 2 := by
    have hc := cross_affine_par τ hp_ac_df
    rw [hA, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD1, hF1] at hc; linarith
  have hx3 : x = 3 := by
    have hc := cross_affine_par τ hp_ae_bf
    rw [hA, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hE0, hE1, hF0, hF1] at hc
    have := (mul_eq_zero.mp (show (x - 1) * (x - 3) = 0 by nlinarith)).resolve_left
      (sub_ne_zero.mpr hx_ne)
    linarith
  exact ⟨τ, hA, hB, hC, eq_pt2_iff.mpr ⟨hx3, hD1⟩,
    eq_pt2_iff.mpr ⟨hE0.trans hx3, by linarith⟩, eq_pt2_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- Every planar 6-point set realizing `seq2` is an invertible affine image of `regHexagonSet`. -/
theorem realizesFlipSeqOnSet_seq2_imp_affineEquiv_regHexagon
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hreal : RealizesFlipSeqOnSet P 6 seq2) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      P.map φ.toEquiv.toEmbedding = regHexagonSet := by
  rcases realizesFlipSeqOnSet_iff P 6 seq2 |>.mp hreal with ⟨pts, hgeom, rfl⟩
  obtain ⟨τ, h0, h1, h2, h3, h4, h5⟩ := seq2_normalized_coords hgeom.injective
    (step_npar hgeom 5 0 (4, 5) (1, 2) 4 5 1 2 0 1 1 2 (by decide))
    (step_par hgeom 5 (2, 3) (4, 5) 2 3 4 5 2 3 0 1 (by decide))
    (step_par hgeom 0 (1, 2) (3, 4) 1 2 3 4 1 2 3 4 (by decide))
    (step_par hgeom 1 (0, 1) (2, 3) 0 1 2 3 0 2 1 4 (by decide))
    (step_par hgeom 5 (0, 1) (4, 5) 0 1 4 5 4 5 0 1 (by decide))
    (step_par hgeom 1 (0, 1) (4, 5) 0 1 4 5 0 2 3 5 (by decide))
    (step_par hgeom 2 (1, 2) (3, 4) 1 2 3 4 0 4 1 5 (by decide))
  let hexIdx : Fin 6 → ZMod 6 := ![3, 4, 2, 5, 1, 0]
  let h : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ regGonPt 6 (hexIdx k)
  obtain ⟨τH, hh0, hh1, hh2, hh3, hh4, hh5⟩ :=
    seq2_normalized_coords (q := h) (regGonPt_injective.comp (by decide))
      (fun hp ↦
        absurd ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mp hp) (by decide))
      ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
      ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
      ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
      ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
      ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
      ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
  have hh_img : Finset.univ.image h = regHexagonSet := by
    have hidx_img : Finset.univ.image hexIdx = (Finset.univ : Finset (ZMod 6)) := by decide
    rw [regHexagonSet_def, regGon_def, ← hidx_img, Finset.image_image]; rfl
  exact ⟨τ.trans τH.symm, image_map_trans_symm_eq τ τH
    (h0.trans hh0.symm) (h1.trans hh1.symm) (h2.trans hh2.symm)
    (h3.trans hh3.symm) (h4.trans hh4.symm) (h5.trans hh5.symm) hh_img⟩

private noncomputable def heptRoot : ℝ :=
  Real.sin (3 * Real.pi / 7) / Real.sin (Real.pi / 7)

private theorem two_lt_heptRoot_and_cubic :
    2 < heptRoot ∧ heptRoot ^ 3 - 2 * heptRoot ^ 2 - heptRoot + 1 = 0 := by
  set θ : ℝ := Real.pi / 7
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by norm_num)
  have hθ_lt_six : θ < Real.pi / 6 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hs_lt_half : s < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lt_six
  have hsin3 : Real.sin (3 * θ) = s * (3 - 4 * s ^ 2) := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
    have hid : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    change 2 * s * c * c + (c ^ 2 - s ^ 2) * s = s * (3 - 4 * s ^ 2)
    nlinarith
  have hy0_eq : heptRoot = 3 - 4 * s ^ 2 := by
    change Real.sin (3 * Real.pi / 7) / s = 3 - 4 * s ^ 2
    rw [show 3 * Real.pi / 7 = 3 * θ by dsimp only [θ]; ring, hsin3]
    field_simp [hs_pos.ne']
  have hsin4 : Real.sin (4 * θ) = 2 * s * c * (heptRoot - 1) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul',
      hy0_eq]
    have hid : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    change 2 * (2 * s * c) * (c ^ 2 - s ^ 2) = 2 * s * c * (3 - 4 * s ^ 2 - 1)
    linear_combination 4 * s * c * hid
  have hsymm : Real.sin (4 * θ) = Real.sin (3 * θ) := by
    rw [show 4 * θ = Real.pi - 3 * θ by dsimp only [θ]; ring, Real.sin_pi_sub]
  have hrel : 2 * c * (heptRoot - 1) = heptRoot := by
    rw [hsin4, hsin3, ← hy0_eq] at hsymm
    exact mul_left_cancel₀ hs_pos.ne' (by linarith)
  have h4c2 : 4 * c ^ 2 = heptRoot + 1 := by rw [hy0_eq]; linarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨by rw [hy0_eq]; nlinarith, ?_⟩
  have hsq : 4 * c ^ 2 * (heptRoot - 1) ^ 2 = heptRoot ^ 2 := by
    calc 4 * c ^ 2 * (heptRoot - 1) ^ 2 = (2 * c * (heptRoot - 1)) ^ 2 := by ring
      _ = heptRoot ^ 2 := by rw [hrel]
  rw [h4c2] at hsq
  linarith [show (heptRoot + 1) * (heptRoot - 1) ^ 2 - heptRoot ^ 2 =
    heptRoot ^ 3 - 2 * heptRoot ^ 2 - heptRoot + 1 by ring]

private theorem eq_heptRoot_of_cubic_of_one_le {y : ℝ} (hy1 : 1 ≤ y)
    (hcub : y ^ 3 - 2 * y ^ 2 - y + 1 = 0) :
    y = heptRoot := by
  obtain ⟨h2, hc0⟩ := two_lt_heptRoot_and_cubic
  have hfac : (y - heptRoot) * (y ^ 2 + (heptRoot - 2) * y + (heptRoot ^ 2 - 2 * heptRoot - 1)) =
      0 := by linear_combination hcub - hc0
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · linarith
  · exfalso
    have hmul : heptRoot * (y ^ 2 + (heptRoot - 2) * y + (heptRoot ^ 2 - 2 * heptRoot - 1)) =
        heptRoot * y ^ 2 + heptRoot * (heptRoot - 2) * y - 1 := by linear_combination hc0
    rw [hquad, mul_zero] at hmul; nlinarith

/-- Algebraic uniqueness of normalized coordinates for Sequence 4: any 6 planar points with
`(q₀, q₁, q₂)` non-collinear, satisfying the six secant parallelisms of `seq4`, and satisfying
`1 ≤ (τ (q 3)) 1` (or `1 ≤ (τ (q 4)) 0`) in the frame `q₀ ↦ (0, 0), q₁ ↦ (0, 1), q₂ ↦ (1, 0)`,
map to `((0, 0), (0, 1), (1, 0), (1, y₀), (y₀, y₀² - y₀), (y₀² - y₀, y₀))` where
`y₀ = heptRoot = sin(3π/7)/sin(π/7)`. -/
private theorem seq4_normalized_coords {q : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hq10 : q 1 ≠ q 0) (hq20 : q 2 ≠ q 0)
    (hnpar : ¬ AreParallelVec (q 2 - q 0) (q 1 - q 0))
    (hp_ab_cd : AreParallelVec (q 1 - q 0) (q 3 - q 2))
    (hp_df_ac : AreParallelVec (q 5 - q 3) (q 2 - q 0))
    (hp_ef_bc : AreParallelVec (q 5 - q 4) (q 2 - q 1))
    (hp_ad_ce : AreParallelVec (q 3 - q 0) (q 4 - q 2))
    (hp_bd_ae : AreParallelVec (q 3 - q 1) (q 4 - q 0))
    (hp_bd_cf : AreParallelVec (q 3 - q 1) (q 5 - q 2))
    (hΔ : (q 2 - q 0) 0 * (q 1 - q 0) 1 - (q 2 - q 0) 1 * (q 1 - q 0) 0 ≠ 0 :=
      det2_ne_zero_of_not_areParallelVec (sub_ne_zero.mpr hq20) (sub_ne_zero.mpr hq10) hnpar)
    (hord : 1 ≤ frameAffineEquiv (q 0) (q 2 - q 0) (q 1 - q 0) hΔ (q 3) 1 ∨
      1 ≤ frameAffineEquiv (q 0) (q 2 - q 0) (q 1 - q 0) hΔ (q 4) 0) :
    let τ := frameAffineEquiv (q 0) (q 2 - q 0) (q 1 - q 0) hΔ
    τ (q 0) = pt2 0 0 ∧ τ (q 1) = pt2 0 1 ∧ τ (q 2) = pt2 1 0 ∧
    τ (q 3) = pt2 1 heptRoot ∧ τ (q 4) = pt2 heptRoot (heptRoot ^ 2 - heptRoot) ∧
    τ (q 5) = pt2 (heptRoot ^ 2 - heptRoot) heptRoot := by
  set τ := frameAffineEquiv (q 0) (q 2 - q 0) (q 1 - q 0) hΔ
  have hA : τ (q 0) = pt2 0 0 := frameAffineEquiv_origin _ _ _ hΔ
  have hB : τ (q 1) = pt2 0 1 := by
    simpa using frameAffineEquiv_add_smul (q 0) (q 2 - q 0) (q 1 - q 0) hΔ 0 1
  have hC : τ (q 2) = pt2 1 0 := by
    simpa using frameAffineEquiv_add_smul (q 0) (q 2 - q 0) (q 1 - q 0) hΔ 1 0
  set x : ℝ := τ (q 5) 0
  set y : ℝ := τ (q 3) 1
  set z : ℝ := τ (q 4) 0
  have hD0 : τ (q 3) 0 = 1 := by
    have hc := cross_affine_par τ hp_ab_cd; rw [hA, hB, hC] at hc; simp at hc; linarith
  have hF1 : τ (q 5) 1 = y := by
    have hc := cross_affine_par τ hp_df_ac
    rw [hA, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one] at hc; linarith
  have hE1 : τ (q 4) 1 = y - z + x := by
    have hc := cross_affine_par τ hp_ef_bc
    rw [hB, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hF1] at hc; linarith
  have eq1 : y * (z - 1) = y - z + x := by
    have hc := cross_affine_par τ hp_ad_ce
    rw [hA, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD0, hE1] at hc; linarith
  have eq2 : (y - 1) * z = y - z + x := by
    have hc := cross_affine_par τ hp_bd_ae
    rw [hA, hB] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD0, hE1] at hc; linarith
  have eq3 : (y - 1) * (x - 1) = y := by
    have hc := cross_affine_par τ hp_bd_cf
    rw [hB, hC] at hc; simp only [PiLp.sub_apply, pt2_zero, pt2_one, hD0, hF1] at hc; linarith
  have hzy : z = y := by linear_combination eq1 - eq2
  have hx : x = y ^ 2 - y := by rw [hzy] at eq2; linarith
  have hcub : y ^ 3 - 2 * y ^ 2 - y + 1 = 0 := by rw [hx] at eq3; linarith
  have hy1 : 1 ≤ y := by rcases hord with hy | hz <;> linarith
  have hy_eq : y = heptRoot := eq_heptRoot_of_cubic_of_one_le hy1 hcub
  exact ⟨hA, hB, hC, eq_pt2_iff.mpr ⟨hD0, hy_eq⟩,
    eq_pt2_iff.mpr ⟨hzy.trans hy_eq, by rw [hE1, hzy, hx, hy_eq]; ring⟩,
    eq_pt2_iff.mpr ⟨hx.trans (by rw [hy_eq]), hF1.trans hy_eq⟩⟩

/-- Every planar 6-point set realizing `seq4` is an invertible affine image of
`regHeptagonMinusSet`. -/
theorem realizesFlipSeqOnSet_seq4_imp_affineEquiv_regHeptagonMinus
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hreal : RealizesFlipSeqOnSet P 6 seq4) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      P.map φ.toEquiv.toEmbedding = regHeptagonMinusSet := by
  rcases realizesFlipSeqOnSet_iff P 6 seq4 |>.mp hreal with ⟨pts, hgeom, rfl⟩
  have hinj := hgeom.injective
  have hnpar : ¬ AreParallelVec (pts 2 - pts 0) (pts 1 - pts 0) := fun hp ↦
    step_npar hgeom 0 5 (0, 1) (4, 5) 0 1 4 5 0 1 0 2 (by decide) hp.symm
  have hΔ : (pts 2 - pts 0) 0 * (pts 1 - pts 0) 1 - (pts 2 - pts 0) 1 * (pts 1 - pts 0) 0 ≠ 0 :=
    det2_ne_zero_of_not_areParallelVec (sub_ne_zero.mpr (hinj.ne (by decide)))
      (sub_ne_zero.mpr (hinj.ne (by decide))) hnpar
  have hord_pts : 1 ≤ frameAffineEquiv (pts 0) (pts 2 - pts 0) (pts 1 - pts 0) hΔ (pts 4) 0 := by
    rcases isGeometricRealization_iff 6 seq4 pts |>.mp hgeom with
      ⟨hmono, α, hα_pos, _, hα_mono, hcrit, hstep⟩
    set α₀ := α ⟨0, by decide⟩
    have hidx0 : ∀ (i : ℕ) (hi : i < 6),
        (⟨(permAtSeqStep 6 seq4 0)[i]! % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ⟨i, hi⟩ := by
      intro i hi; ext; simp only [permAtSeqStep_def]; interval_cases i <;> decide
    have hlt_rotX : ∀ (i j : Fin 6), i < j →
        (¬ ∃ lr ∈ seq4[0]!, lr.1 ≤ i.1 ∧ j.1 ≤ lr.2) →
        rotX α₀ (pts i) < rotX α₀ (pts j) := by
      intro i j hij hnot
      obtain ⟨t, ht⟩ := hcrit i j (ne_of_lt hij)
      have ht_ne : t ≠ ⟨0, by decide⟩ := by
        rintro rfl
        have hc := rotX_critAngle (pts j - pts i)
        rw [← ht, rotX_sub, sub_eq_zero] at hc
        have hs := (hstep ⟨0, by decide⟩ i.1 j.1 hij j.2).1
        dsimp only at hs; rw [hidx0 i.1 (by omega), hidx0 j.1 j.2] at hs
        exact hnot (hs.mp hc.symm)
      have hα0_lt : α₀ < critAngle (pts j - pts i) :=
        ht ▸ hα_mono (Nat.pos_of_ne_zero (fun h ↦ ht_ne (Fin.ext h)))
      have hpos := rotX_pos_of_lt_critAngle
        (by have := hmono hij; simp only [PiLp.sub_apply]; linarith)
        (le_of_lt (hα_pos _)) hα0_lt
      rw [rotX_sub] at hpos; linarith
    have hrx_ab : rotX α₀ (pts 1 - pts 0) = 0 := by
      have hs := (hstep ⟨0, by decide⟩ 0 1 (by omega) (by omega)).1.mpr
        ⟨(0, 1), by decide, le_rfl, le_rfl⟩
      dsimp only at hs; rw [hidx0 0 (by omega), hidx0 1 (by omega)] at hs
      have hs' : rotX α₀ (pts 0) = rotX α₀ (pts 1) := hs
      rw [rotX_sub, hs', sub_self]
    have hrx_ac : 0 < rotX α₀ (pts 2 - pts 0) := by
      rw [rotX_sub]; linarith [hlt_rotX 0 2 (by decide) (by decide)]
    have hrx_ce : 0 < rotX α₀ (pts 4 - pts 2) := by
      rw [rotX_sub]; linarith [hlt_rotX 2 4 (by decide) (by decide)]
    set τ := frameAffineEquiv (pts 0) (pts 2 - pts 0) (pts 1 - pts 0) hΔ
    have he_decomp := eq_origin_add_smul_of_frameAffineEquiv
      (pts 0) (pts 2 - pts 0) (pts 1 - pts 0) hΔ (pts 4)
    have hsub_e : pts 4 - pts 0 =
        (τ (pts 4) 0) • (pts 2 - pts 0) + (τ (pts 4) 1) • (pts 1 - pts 0) := by
      ext k; have hk := congrArg (· k) he_decomp
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢; linarith
    have hrx_ea : rotX α₀ (pts 4 - pts 0) = (τ (pts 4) 0) * rotX α₀ (pts 2 - pts 0) := by
      rw [hsub_e]
      have hlin : ∀ (s t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
          rotX α₀ (s • u + t • v) = s * rotX α₀ u + t * rotX α₀ v := fun s t u v ↦ by
        simp only [rotX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin, hrx_ab, mul_zero, add_zero]
    have hrx_diff : rotX α₀ (pts 2 - pts 0) < rotX α₀ (pts 4 - pts 0) := by
      linarith [show rotX α₀ (pts 4 - pts 0) - rotX α₀ (pts 2 - pts 0) = rotX α₀ (pts 4 - pts 2) by
        simp only [rotX_sub]; ring]
    rw [hrx_ea] at hrx_diff
    exact le_of_lt (by nlinarith)
  have hpts_norm := seq4_normalized_coords (hinj.ne (by decide)) (hinj.ne (by decide)) hnpar
    (step_par hgeom 0 (0, 1) (2, 3) 0 1 2 3 0 1 2 3 (by decide))
    (step_par hgeom 5 (1, 2) (4, 5) 1 2 4 5 3 5 0 2 (by decide))
    (step_par hgeom 6 (0, 1) (3, 4) 0 1 3 4 4 5 1 2 (by decide))
    (step_par hgeom 1 (1, 2) (3, 4) 1 2 3 4 0 3 2 4 (by decide))
    (step_par hgeom 2 (0, 1) (2, 3) 0 1 2 3 1 3 0 4 (by decide))
    (step_par hgeom 2 (0, 1) (4, 5) 0 1 4 5 1 3 2 5 (by decide))
    hΔ (Or.inr hord_pts)
  let heptIdx : Fin 6 → ZMod 7 := ![5, 4, 6, 3, 2, 1]
  let g : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ regGonPt 7 (heptIdx k)
  have hg_inj : Function.Injective g := regGonPt_injective.comp (by decide)
  have hg_npar : ¬ AreParallelVec (g 2 - g 0) (g 1 - g 0) :=
    fun hp ↦ absurd ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mp hp) (by decide)
  have hΔG : (g 2 - g 0) 0 * (g 1 - g 0) 1 - (g 2 - g 0) 1 * (g 1 - g 0) 0 ≠ 0 :=
    det2_ne_zero_of_not_areParallelVec (sub_ne_zero.mpr (hg_inj.ne (by decide)))
      (sub_ne_zero.mpr (hg_inj.ne (by decide))) hg_npar
  have hord_G : 1 ≤ frameAffineEquiv (g 0) (g 2 - g 0) (g 1 - g 0) hΔG (g 3) 1 := by
    set τG := frameAffineEquiv (g 0) (g 2 - g 0) (g 1 - g 0) hΔG
    have hA : τG (g 0) = pt2 0 0 := frameAffineEquiv_origin _ _ _ hΔG
    have hB : τG (g 1) = pt2 0 1 := by
      simpa using frameAffineEquiv_add_smul (g 0) (g 2 - g 0) (g 1 - g 0) hΔG 0 1
    have hC : τG (g 2) = pt2 1 0 := by
      simpa using frameAffineEquiv_add_smul (g 0) (g 2 - g 0) (g 1 - g 0) hΔG 1 0
    have hD0 : τG (g 3) 0 = 1 := by
      have hc := cross_affine_par τG
        ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide) :
          AreParallelVec (g 1 - g 0) (g 3 - g 2))
      rw [hA, hB, hC] at hc; simp at hc; linarith
    have hcos_rel : (g 3 - g 2) 0 = (τG (g 3) 1) * (g 1 - g 0) 0 := by
      have hk := congrArg (· 0) (eq_origin_add_smul_of_frameAffineEquiv
        (g 0) (g 2 - g 0) (g 1 - g 0) hΔG (g 3))
      rw [hD0] at hk
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul] at hk ⊢
      linarith
    have hcos_refl : ∀ (k : ZMod 7) (n : ℕ) (m : ℝ), k.val = n → 2 * (n : ℝ) = 14 - m →
        (regGonPt 7 k) 0 = Real.cos (m * Real.pi / 7) := fun k n m hn hm ↦ by
      rw [regGonPt_apply_zero, hn]; push_cast
      rw [show 2 * Real.pi * (n : ℝ) / 7 = 2 * Real.pi - m * Real.pi / 7 by
        linear_combination (Real.pi / 7) * hm, Real.cos_two_pi_sub]
    have hg3_0 : g 3 0 = Real.cos (6 * Real.pi / 7) := by
      change (regGonPt 7 3) 0 = _; rw [regGonPt_apply_zero]
      have hv : (3 : ZMod 7).val = 3 := rfl
      rw [hv]; push_cast; ring_nf
    have hg1_0 : g 1 0 = Real.cos (6 * Real.pi / 7) := hcos_refl 4 4 6 rfl (by norm_num)
    have hg0_0 : g 0 0 = Real.cos (4 * Real.pi / 7) := hcos_refl 5 5 4 rfl (by norm_num)
    have hg2_0 : g 2 0 = Real.cos (2 * Real.pi / 7) := hcos_refl 6 6 2 rfl (by norm_num)
    have hcos_64 : Real.cos (6 * Real.pi / 7) < Real.cos (4 * Real.pi / 7) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hcos_42 : Real.cos (4 * Real.pi / 7) < Real.cos (2 * Real.pi / 7) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    simp only [PiLp.sub_apply, hg3_0, hg2_0, hg1_0, hg0_0] at hcos_rel
    nlinarith
  have hg_norm := seq4_normalized_coords (hg_inj.ne (by decide)) (hg_inj.ne (by decide)) hg_npar
    ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
    ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
    ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
    ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
    ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
    ((areParallelVec_regGonPt_sub_iff (by decide) (by decide)).mpr (by decide))
    hΔG (Or.inl hord_G)
  set τ := frameAffineEquiv (pts 0) (pts 2 - pts 0) (pts 1 - pts 0) hΔ
  set τG := frameAffineEquiv (g 0) (g 2 - g 0) (g 1 - g 0) hΔG
  rcases hpts_norm with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
  rcases hg_norm with ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
  have hg_img : Finset.univ.image g = regHeptagonMinusSet := by
    have hidx_img : Finset.univ.image heptIdx = (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
    rw [regHeptagonMinusSet_def, cycSet_def, ← hidx_img, Finset.image_image]; rfl
  exact ⟨τ.trans τG.symm, image_map_trans_symm_eq τ τG
    (hp0.trans hg0.symm) (hp1.trans hg1.symm) (hp2.trans hg2.symm)
    (hp3.trans hg3.symm) (hp4.trans hg4.symm) (hp5.trans hg5.symm) hg_img⟩

/-- There exists an invertible planar affine transformation under which `regHexagonSet` realizes
`seq2`. -/
theorem exists_affineEquiv_regHexagon_realizes_seq2 :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      RealizesFlipSeqOnSet (regHexagonSet.map φ.toEquiv.toEmbedding) 6 seq2 := by
  obtain ⟨seq, hmem, φ, hreal⟩ :=
    exists_affineEquiv_realizes_table2_of_card_six card_regHexagonSet
      not_singlyDetermines_regHexagonSet
  rw [mem_table2Seqs_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact absurd (collinear_of_map_affineEquiv φ (collinear_of_realizesFlipSeqOnSet_seq0 hreal))
      noncollinear_regHexagonSet
  · exact absurd hreal not_realizesFlipSeqOnSet_seq1
  · exact ⟨φ, hreal⟩
  · exact absurd hreal not_realizesFlipSeqOnSet_seq3
  · obtain ⟨ψ, hψ⟩ := realizesFlipSeqOnSet_seq4_imp_affineEquiv_regHeptagonMinus hreal
    rw [finset_map_affineEquiv_comp] at hψ
    exact absurd hψ (not_affineEquiv_regHexagon_regHeptagonMinus (φ.trans ψ))

/-- There exists an invertible planar affine transformation under which `regHeptagonMinusSet`
realizes `seq4`. -/
theorem exists_affineEquiv_regHeptagonMinus_realizes_seq4 :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      RealizesFlipSeqOnSet (regHeptagonMinusSet.map φ.toEquiv.toEmbedding) 6 seq4 := by
  obtain ⟨seq, hmem, φ, hreal⟩ :=
    exists_affineEquiv_realizes_table2_of_card_six card_regHeptagonMinusSet
      not_singlyDetermines_regHeptagonMinusSet
  rw [mem_table2Seqs_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact absurd (collinear_of_map_affineEquiv φ (collinear_of_realizesFlipSeqOnSet_seq0 hreal))
      noncollinear_regHeptagonMinusSet
  · exact absurd hreal not_realizesFlipSeqOnSet_seq1
  · obtain ⟨ψ, hψ⟩ := realizesFlipSeqOnSet_seq2_imp_affineEquiv_regHexagon hreal
    rw [finset_map_affineEquiv_comp] at hψ
    have hsymm : regHexagonSet.map (φ.trans ψ).symm.toEquiv.toEmbedding = regHeptagonMinusSet := by
      rw [← hψ, finset_map_affineEquiv_comp]; ext p; simp
    exact absurd hsymm (not_affineEquiv_regHexagon_regHeptagonMinus (φ.trans ψ).symm)
  · exact absurd hreal not_realizesFlipSeqOnSet_seq3
  · exact ⟨φ, hreal⟩

end Seq2AndSeq4

/-! ### Main Classification of Six-Point Sets Without Singly-Determined Directions -/

section Classification

/-- **Classification of planar non-collinear 6-point sets without singly-determined directions**:
every planar 6-point set $P \subset \mathbb{R}^2$ that is non-collinear and has no
singly-determined direction is affinely equivalent to either the regular heptagon without a vertex
(`regHeptagonMinusSet`) or the regular hexagon (`regHexagonSet`). -/
theorem six_noncollinear_no_singlyDetermines_affine_equiv
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card = 6)
    (hncol : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hno_single : ∀ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), ¬ SinglyDetermines P ℓ) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      P.map φ.toEquiv.toEmbedding = regHeptagonMinusSet ∨
        P.map φ.toEquiv.toEmbedding = regHexagonSet := by
  obtain ⟨seq, hmem, φ₁, hreal⟩ :=
    exists_affineEquiv_realizes_table2_of_card_six hcard hno_single
  rw [mem_table2Seqs_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact absurd (collinear_of_map_affineEquiv φ₁ (collinear_of_realizesFlipSeqOnSet_seq0 hreal))
      hncol
  · exact absurd hreal not_realizesFlipSeqOnSet_seq1
  · obtain ⟨φ₂, h2⟩ := realizesFlipSeqOnSet_seq2_imp_affineEquiv_regHexagon hreal
    rw [finset_map_affineEquiv_comp] at h2
    exact ⟨φ₁.trans φ₂, Or.inr h2⟩
  · exact absurd hreal not_realizesFlipSeqOnSet_seq3
  · obtain ⟨φ₂, h4⟩ := realizesFlipSeqOnSet_seq4_imp_affineEquiv_regHeptagonMinus hreal
    rw [finset_map_affineEquiv_comp] at h4
    exact ⟨φ₁.trans φ₂, Or.inl h4⟩

/-- **Non-existence of 6-point planar all-even sets**: no all-even finite subset of
$\mathbb{R}^2$ has cardinality $6$. -/
theorem no_isAllEven_card_six {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A) :
    A.card ≠ 6 := by
  intro hcard
  obtain ⟨φ, hG | hH⟩ := six_noncollinear_no_singlyDetermines_affine_equiv hcard
    (noncollinear_of_isAllEven hA) (fun _ hs ↦ hs.not_isAllEven (by omega) hA)
  · exact not_isAllEven_regHeptagonMinusSet (hG ▸ (isAllEven_map_affineEquiv φ A).mpr hA)
  · exact not_isAllEven_regHexagonSet (hH ▸ (isAllEven_map_affineEquiv φ A).mpr hA)

end Classification

end Papers.arxiv_2610_38864
