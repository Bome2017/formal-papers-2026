module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12283.CompactTree
public import Papers.arxiv_2609_12283.LevyAreaWindingIntegral
public import Papers.arxiv_2609_12283.Signature

/-!
# Tree-Likeness of Signature Curves and Vanishing Signatures of Tree-Like Paths

This module formalizes Section 3 and the forward direction of Theorem 5.1 of Schachermayer,
Teichmann, and Tissot-Daguette:

- `truncPathSignature_two_eq_one_iff` and `truncPathSignature_two_eq_one_of_isTreeLikePath`
  (Lemma 3.4): a continuous bounded-variation planar path `β` has
  `Sig^{\le 2}_{0, 1}(β) = 1` if and only if `β(0) = β(1)` and `levyArea β = 0`; in particular,
  `Sig^{\le 2}_{0, 1}(β) = 1` whenever `β` is tree-like.
- `exists_continuous_factor_truncSignatureCurve_of_isTreeLikePath` and
  `isTreeLikePath_truncSignatureCurve` (Proposition 3.5): if `γ`
  factors over a continuous loop `τ : [0, 1] → T` in a compact tree `T`, then for every `N`, the
  truncated signature curve `t ↦ Sig^{\le N}_{0, t}(γ)` factors continuously over the same loop `τ`.
- `exists_continuous_factor_signatureCurve_of_isTreeLikePath` and `isTreeLikePath_signatureCurve`:
  the full signature curve `t ↦ Sig_{0, t}(γ) ∈ T((ℝ^d))` also factors continuously over `τ`.
- `pathSignature_eq_one_of_isTreeLikePath` (Theorem 5.1, forward direction):
  every continuous bounded-variation tree-like path `γ : [0, 1] → ℝ^d` satisfies
  `Sig_{0, 1}(γ) = 1`.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 3, Lemma `\label{lem:2DTreeLikeLemma}`:
  `truncPathSignature_two_eq_one_iff`, `truncPathSignature_two_eq_one_of_isTreeLikePath`.
- Section 3, Proposition `\label{prop:lifts-tree-like}`:
  `exists_continuous_factor_truncSignatureCurve_of_isTreeLikePath`,
  `isTreeLikePath_truncSignatureCurve`, `exists_continuous_factor_signatureCurve_of_isTreeLikePath`,
  `isTreeLikePath_signatureCurve`.
- Section 5, Theorem `\label{thm:main}` (forward direction):
  `pathSignature_eq_one_of_isTreeLikePath`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Truncated signature coordinates and Lemma 3.4 -/

private lemma wordCoordLinearMap_truncPathSignature_of_le {d : ℕ}
    (γ : I → EuclideanSpace ℝ (Fin d)) (N : ℕ) {w : List (Fin d)} (hw : w.length ≤ N)
    {s t : I} (hst : s ≤ t) :
    TruncatedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) w
        (truncPathSignature γ N s t) =
      sigWordLe γ w s t := by
  rw [show truncPathSignature γ N s t = (pathSignature γ s t).truncateAlgHom N from rfl,
    TruncatedTensorAlgebra.wordCoordLinearMap_truncateAlgHom _ hw,
    pathSignature_of_le γ hst, wordCoordLinearMap_pathSignatureLe]

/-- Characterization of `Sig^{\le N}_{s, t}(γ) = 1` for `s ≤ t` by vanishing of all nonempty word
coordinates of length `≤ N`. -/
theorem truncPathSignature_eq_one_iff {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (N : ℕ) {s t : I} (hst : s ≤ t) :
    truncPathSignature γ N s t = 1 ↔
      ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ N → sigWordLe γ w s t = 0 := by
  let b := EuclideanSpace.stdBasis d
  let e := TruncatedTensorAlgebra.algEquivTruncatedTensor b N
  constructor
  · intro h1 w hw1 hwN
    rw [← wordCoordLinearMap_truncPathSignature_of_le γ N hwN hst, h1]
    have h1eq : (1 : TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) =
        (1 : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))).truncateAlgHom N :=
      map_one (ExtendedTensorAlgebra.truncateAlgHom N)
    rw [h1eq, TruncatedTensorAlgebra.wordCoordLinearMap_truncateAlgHom b hwN,
      ExtendedTensorAlgebra.wordCoordLinearMap_one_of_ne_nil b
        (List.ne_nil_of_length_pos (by omega))]
  · intro hzero
    apply e.injective
    rw [map_one]
    ext j u
    have hjN : j.val ≤ N := Nat.le_of_lt_succ j.isLt
    have hlen : (List.ofFn u).length ≤ N := by simp [hjN]
    rw [TruncatedTensorAlgebra.coeff_algEquivTruncatedTensor,
      wordCoordLinearMap_truncPathSignature_of_le γ N hlen hst]
    by_cases hj0 : j.val = 0
    · have hnil : List.ofFn u = [] := List.eq_nil_iff_length_eq_zero.mpr (by simp [hj0])
      rw [hnil, sigWordLe_nil, TruncatedTensor.coeff_one, ite_eq_left hj0]
    · have hw1 : 1 ≤ (List.ofFn u).length := by simp; omega
      rw [hzero (List.ofFn u) hw1 hlen, TruncatedTensor.coeff_one, ite_eq_right hj0]

/-- **Planar level-2 signature characterization** (Lemma 3.4):
for a continuous bounded-variation planar path `β`, `Sig^{\le 2}_{0, 1}(β) = 1` if and only if
`β` is a closed loop (`β 0 = β 1`) with vanishing Lévy area (`levyArea β = 0`). -/
theorem truncPathSignature_two_eq_one_iff {β : I → EuclideanSpace ℝ (Fin 2)}
    (hβ : IsContBV β) :
    truncPathSignature β 2 0 1 = 1 ↔ β 0 = β 1 ∧ levyArea β = 0 := by
  have h1 : ∀ i : Fin 2, sigWordLe β [i] 0 1 = β 1 i - β 0 i := fun i ↦ by
    rw [sigWordLe_singleton hβ i zero_le_one,
      coordPath_apply_Icc β i (Set.right_mem_Icc.mpr zero_le_one),
      coordPath_apply_Icc β i (Set.left_mem_Icc.mpr zero_le_one)]
    rfl
  have h01 : sigWordLe β [0, 1] 0 1 =
      stieltjesIntegral (fun t ↦ planarX β t - β 0 0) (planarY β) 0 1 := by
    rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, sigWordLe_append_singleton]
    refine stieltjesIntegral_congr_left fun t ht ↦ ?_
    rw [sigWordLe_singleton hβ 0 ht.1, coordPath_apply_Icc β 0 ht,
      coordPath_apply_Icc β 0 (Set.left_mem_Icc.mpr zero_le_one)]
    let s : I := ⟨t, ht⟩
    change β s 0 - β 0 0 = planarX β s - β 0 0
    rw [planarX_apply]
  rw [truncPathSignature_eq_one_iff 2 zero_le_one]
  change (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ 2 → sigWordLe β w 0 1 = 0) ↔
    β 0 = β 1 ∧ levyArea β = 0
  constructor
  · intro hw
    have hclosed : β 0 = β 1 := by
      ext i
      have hi := hw [i] (by simp) (by simp)
      rw [h1 i, sub_eq_zero] at hi
      exact hi.symm
    have ha : levyArea β = 0 := by
      rw [levyArea_eq_stieltjesIntegral_sub_start hβ hclosed, ← h01]
      exact hw [0, 1] (by simp) (by simp)
    exact ⟨hclosed, ha⟩
  · rintro ⟨hclosed, ha⟩ w hw1 hw2
    have hsingle : ∀ i : Fin 2, sigWordLe β [i] 0 1 = 0 := fun i ↦ by
      rw [h1 i, hclosed, sub_self]
    have hshuf : ∀ i j : Fin 2, sigWordLe β [i, j] 0 1 + sigWordLe β [j, i] 0 1 = 0 := by
      intro i j
      have hs := sigWordLe_mul_sigWordLe hβ zero_le_one [i] [j]
      rw [hsingle i, hsingle j, mul_zero, List.shufSum_cons_cons, List.shufSum_nil_left,
        List.shufSum_nil_right] at hs
      exact hs.symm
    have h01_zero : sigWordLe β [0, 1] 0 1 = 0 := by
      rw [h01, ← levyArea_eq_stieltjesIntegral_sub_start hβ hclosed, ha]
    match w with
    | [] => simp at hw1
    | [i] => exact hsingle i
    | [i, j] =>
        fin_cases i <;> fin_cases j <;> dsimp
        · have h00 := hshuf 0 0
          linarith
        · exact h01_zero
        · have h10 := hshuf 0 1
          linarith
        · have h11 := hshuf 1 1
          linarith
    | _ :: _ :: _ :: _ => simp at hw2

/-- **Vanishing level-2 signature of tree-like planar curves** (Lemma 3.4): every continuous
bounded-variation tree-like planar path `β`
satisfies `Sig^{\le 2}_{0, 1}(β) = 1`. -/
theorem truncPathSignature_two_eq_one_of_isTreeLikePath {β : I → EuclideanSpace ℝ (Fin 2)}
    (hβ : IsContBV β) (htree : IsTreeLikePath β) :
    truncPathSignature β 2 0 1 = 1 :=
  (truncPathSignature_two_eq_one_iff hβ).mpr
    ⟨htree.endpoints_eq, levyArea_eq_zero_of_isTreeLikePath hβ htree⟩

/-! ### Proposition 3.5: Tree-likeness of signature curves -/

private def subintervalMap (s t : I) (hst : s ≤ t) (r : I) : I :=
  ⟨(s : ℝ) + (r : ℝ) * ((t : ℝ) - (s : ℝ)),
    add_nonneg s.2.1 (mul_nonneg r.2.1 (sub_nonneg.mpr hst)),
    by
      have hst' : (s : ℝ) ≤ (t : ℝ) := hst
      have hr1 : (r : ℝ) ≤ 1 := r.2.2
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      nlinarith [r.2.1]⟩

private lemma continuous_subintervalMap (s t : I) (hst : s ≤ t) :
    Continuous (subintervalMap s t hst) :=
  Continuous.subtype_mk
    (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

private lemma monotone_subintervalMap (s t : I) (hst : s ≤ t) :
    Monotone (subintervalMap s t hst) := fun _ _ huv ↦ by
  apply Subtype.mk_le_mk.mpr
  change (s : ℝ) + _ * ((t : ℝ) - (s : ℝ)) ≤ (s : ℝ) + _ * ((t : ℝ) - (s : ℝ))
  gcongr
  exact sub_nonneg.mpr hst

private lemma subintervalMap_zero (s t : I) (hst : s ≤ t) :
    subintervalMap s t hst 0 = s := by
  ext; simp [subintervalMap]

private lemma subintervalMap_one (s t : I) (hst : s ≤ t) :
    subintervalMap s t hst 1 = t := by
  ext; simp [subintervalMap]

private lemma sigWordLe_append_singleton_eq_zero_of_fiber {T : Type} [MetricSpace T]
    [IsCompactTree T] {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {τ : I → T} (hτ_cont : Continuous τ) {ψ : T → EuclideanSpace ℝ (Fin d)}
    (hψ_cont : Continuous ψ) (hfac : γ = ψ ∘ τ)
    {N : ℕ} {ψN : T → TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N}
    (hψN_cont : Continuous ψN) (hψN_fac : truncSignatureCurve γ N = ψN ∘ τ)
    {s t : I} (hst : s ≤ t) (hτ_eq : τ s = τ t)
    (w : List (Fin d)) (hw : w.length ≤ N) (j : Fin d) :
    sigWordLe γ (w ++ [j]) s t = 0 := by
  let b := EuclideanSpace.stdBasis d
  let φ : I → I := subintervalMap s t hst
  have hφ_cont : Continuous φ := continuous_subintervalMap s t hst
  have hφ_mono : Monotone φ := monotone_subintervalMap s t hst
  have hφ0 : φ 0 = s := subintervalMap_zero s t hst
  have hφ1 : φ 1 = t := subintervalMap_one s t hst
  let g₁ : T → ℝ := fun x ↦
    TruncatedTensorAlgebra.wordCoordLinearMap b w (truncPathSignature γ N s 0 * ψN x)
  have hg₁_cont : Continuous g₁ :=
    (LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_const.mul hψN_cont)
  let g₂ : T → ℝ := fun x ↦ ψ x j - γ s j
  have hcoord_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) :=
    LipschitzWith.continuous (K := 1) fun x y ↦ by
      rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul,
        ← ofReal_norm, ← ofReal_norm, ← PiLp.sub_apply]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (x - y) j)
  have hg₂_cont : Continuous g₂ := (hcoord_cont.comp hψ_cont).sub continuous_const
  let Ψ : T → EuclideanSpace ℝ (Fin 2) := fun x ↦ ofComplex ⟨g₁ x, g₂ x⟩
  have hΨ_cont : Continuous Ψ := by
    have hC : Continuous (fun x : T ↦ (⟨g₁ x, g₂ x⟩ : ℂ)) := by
      rw [show (fun x : T ↦ (⟨g₁ x, g₂ x⟩ : ℂ)) =
          fun x ↦ (g₁ x : ℂ) + (g₂ x : ℂ) * Complex.I by
        funext x; apply Complex.ext <;>
          simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]]
      exact (Complex.continuous_ofReal.comp hg₁_cont).add
        ((Complex.continuous_ofReal.comp hg₂_cont).mul continuous_const)
    exact continuous_ofComplex.comp hC
  let Z : I → EuclideanSpace ℝ (Fin 2) := Ψ ∘ (τ ∘ φ)
  have hZ_tree : IsTreeLikePath Z :=
    IsTreeLikePath.of_compactTree (hτ_cont.comp hφ_cont)
      (by simp [φ, hφ0, hφ1, hτ_eq]) hΨ_cont rfl
  have hZ0 : ∀ r : I, Z r 0 = sigWordLe γ w s (φ r) := by
    intro r
    have hsr : s ≤ φ r := hφ0 ▸ hφ_mono r.2.1
    have hmul : truncSignatureCurve γ N (φ r) =
        truncSignatureCurve γ N s * truncPathSignature γ N s (φ r) :=
      truncPathSignature_mul hγ N 0 s (φ r)
    have hinv : truncPathSignature γ N s (φ r) =
        truncPathSignature γ N s 0 * ψN (τ (φ r)) := by
      have hψr : ψN (τ (φ r)) = truncSignatureCurve γ N (φ r) :=
        (congrFun hψN_fac (φ r)).symm
      rw [hψr, hmul, ← mul_assoc,
        show truncSignatureCurve γ N s = truncPathSignature γ N 0 s from rfl,
        truncPathSignature_symm, one_mul]
    change g₁ (τ (φ r)) = sigWordLe γ w s (φ r)
    dsimp [g₁]
    rw [← hinv, wordCoordLinearMap_truncPathSignature_of_le γ N hw hsr]
  have hZ1 : ∀ r : I, Z r 1 = γ (φ r) j - γ s j := by
    intro r
    change g₂ (τ (φ r)) = γ (φ r) j - γ s j
    dsimp [g₂]
    rw [show ψ (τ (φ r)) = γ (φ r) from (congrFun hfac (φ r)).symm]
  let φExt : ℝ → ℝ := Set.IccExtend zero_le_one (fun r : I ↦ (φ r : ℝ))
  have hφExt_cont : Continuous φExt := (continuous_subtype_val.comp hφ_cont).Icc_extend'
  have hφExt_mono : Monotone φExt := fun _ _ hab ↦
    hφ_mono (Set.monotone_projIcc zero_le_one hab)
  have hφExt_apply : ∀ r : I, φExt r = (φ r : ℝ) := fun r ↦
    Set.IccExtend_of_mem zero_le_one (fun u : I ↦ (φ u : ℝ)) r.2
  have hZ_bv : IsContBV Z := by
    let Zext : ℝ → EuclideanSpace ℝ (Fin 2) := Set.IccExtend zero_le_one Z
    have hZext_eq : (fun t : I ↦ Zext t) = Z :=
      funext fun t ↦ Set.IccExtend_of_mem zero_le_one Z t.2
    rw [← hZext_eq]
    refine IsContBV.of_isContBVOn_Icc (isContBVOn_euclidean_iff.mpr fun k ↦ ?_)
    fin_cases k
    · have hcongr : Set.EqOn (fun x : ℝ ↦ Zext x 0)
          ((fun u : ℝ ↦ sigWordLe γ w s u) ∘ φExt) (Set.Icc 0 1) := by
        intro x hx
        dsimp [Zext]
        rw [Set.IccExtend_of_mem zero_le_one Z hx, hZ0 ⟨x, hx⟩, hφExt_apply ⟨x, hx⟩]
      refine ((isContBVOn_sigWordLe hγ w hst).comp_monotoneOn
        hφExt_cont.continuousOn (hφExt_mono.monotoneOn _) fun x hx ↦ ?_).congr hcongr.symm
      rw [hφExt_apply ⟨x, hx⟩]
      exact ⟨hφ0 ▸ hφ_mono hx.1, hφ1 ▸ hφ_mono hx.2⟩
    · have hcongr : Set.EqOn (fun x : ℝ ↦ Zext x 1)
          ((fun u : ℝ ↦ coordPath γ j u - γ s j) ∘ φExt) (Set.Icc 0 1) := by
        intro x hx
        dsimp [Zext]
        rw [Set.IccExtend_of_mem zero_le_one Z hx, hZ1 ⟨x, hx⟩, hφExt_apply ⟨x, hx⟩, coordPath_coe]
      refine (((isContBVOn_coordPath hγ j s t).sub (IsContBVOn.const _ s t)).comp_monotoneOn
        hφExt_cont.continuousOn (hφExt_mono.monotoneOn _) fun x hx ↦ ?_).congr hcongr.symm
      rw [hφExt_apply ⟨x, hx⟩]
      exact ⟨hφ0 ▸ hφ_mono hx.1, hφ1 ▸ hφ_mono hx.2⟩
  have hZ2 := (truncPathSignature_eq_one_iff 2 zero_le_one).mp
    (truncPathSignature_two_eq_one_of_isTreeLikePath hZ_bv hZ_tree) [0, 1] (by simp) (by simp)
  rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, sigWordLe_append_singleton] at hZ2
  let c₀ : ℝ := sigWordLe γ w s s
  have hstieltjes_eq :
      stieltjesIntegral (fun u ↦ sigWordLe Z [0] 0 u) (coordPath Z 1) 0 1 =
        stieltjesIntegral (fun u ↦ sigWordLe γ w s u) (coordPath γ j) s t := by
    have hL :
        stieltjesIntegral (fun u ↦ sigWordLe Z [0] 0 u) (coordPath Z 1) 0 1 =
        stieltjesIntegral ((fun v ↦ sigWordLe γ w s v - c₀) ∘ φExt)
          ((fun v ↦ coordPath γ j v - γ s j) ∘ φExt) 0 1 := by
      refine (stieltjesIntegral_congr_left fun x hx ↦ ?_).trans
        (stieltjesIntegral_congr_right fun x hx ↦ ?_)
      · rw [sigWordLe_singleton hZ_bv 0 hx.1,
          coordPath_apply_Icc Z 0 hx, coordPath_apply_Icc Z 0 (Set.left_mem_Icc.mpr zero_le_one)]
        change Z ⟨x, hx⟩ 0 - Z 0 0 = sigWordLe γ w s (φExt x) - c₀
        rw [hZ0 ⟨x, hx⟩, hZ0 0, hφ0, hφExt_apply ⟨x, hx⟩]
      · rw [coordPath_apply_Icc Z 1 hx, hZ1 ⟨x, hx⟩, Function.comp_apply,
          hφExt_apply ⟨x, hx⟩, coordPath_coe]
    have hφExt0 : φExt 0 = (s : ℝ) := (hφExt_apply 0).trans (congrArg Subtype.val hφ0)
    have hφExt1 : φExt 1 = (t : ℝ) := (hφExt_apply 1).trans (congrArg Subtype.val hφ1)
    have hγ_eq : γ t = γ s := by
      rw [show γ t = ψ (τ t) from congrFun hfac t, ← hτ_eq,
        show ψ (τ s) = γ s from (congrFun hfac s).symm]
    have hcomp := stieltjesIntegral_comp_monotoneOn
      (f := fun v ↦ sigWordLe γ w s v - c₀) (g := fun v ↦ coordPath γ j v - γ s j)
      zero_le_one hφExt_cont.continuousOn
      (hφExt_mono.monotoneOn _) hφExt0 hφExt1
      ((isContBVOn_sigWordLe hγ w hst).continuousOn.sub continuousOn_const)
      ((isContBVOn_coordPath hγ j s t).sub (IsContBVOn.const _ s t))
    have hsubR := stieltjesIntegral_sub_right
      (f := fun v ↦ sigWordLe γ w s v - c₀)
      ((isContBVOn_sigWordLe hγ w hst).continuousOn.sub continuousOn_const)
      (isContBVOn_coordPath hγ j s t) (IsContBVOn.const (γ s j) s t)
    have hsubL := stieltjesIntegral_sub_left
      (f₁ := fun v ↦ sigWordLe γ w s v) (f₂ := fun _ ↦ c₀)
      (isContBVOn_sigWordLe hγ w hst).continuousOn continuousOn_const
      (g := coordPath γ j) (a := s) (b := t)
    rw [hL, hcomp, hsubR, stieltjesIntegral_const_right, sub_zero, hsubL,
      stieltjesIntegral_const_left c₀ hst (isContBVOn_coordPath hγ j s t),
      coordPath_coe, coordPath_coe, hγ_eq, sub_self, mul_zero, sub_zero]
  rw [sigWordLe_append_singleton, ← hstieltjes_eq]
  exact hZ2

/-- **Tree-likeness of truncated signature curves** (Proposition 3.5): if `γ : [0, 1] → ℝ^d` is
continuous of bounded variation and
factors continuously over a continuous loop `τ : [0, 1] → T` in a compact metric tree `T`, then
for every `N : ℕ`, the level-`N` truncated signature curve `t ↦ Sig^{\le N}_{0, t}(γ)` also
factors continuously over `τ`. -/
theorem exists_continuous_factor_truncSignatureCurve_of_isTreeLikePath {T : Type}
    [MetricSpace T] [IsCompactTree T] {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) {τ : I → T} (hτ_cont : Continuous τ)
    {ψ : T → EuclideanSpace ℝ (Fin d)} (hψ_cont : Continuous ψ) (hfac : γ = ψ ∘ τ) (N : ℕ) :
    ∃ ψN : T → TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N,
      Continuous ψN ∧ truncSignatureCurve γ N = ψN ∘ τ := by
  induction N with
  | zero =>
      refine ⟨fun _ ↦ 1, continuous_const, funext fun t ↦ ?_⟩
      rw [show truncSignatureCurve γ 0 t = truncPathSignature γ 0 0 t from rfl,
        (truncPathSignature_eq_one_iff 0 t.2.1).mpr fun w hw1 hw0 ↦ by omega]
      rfl
  | succ N ih =>
      obtain ⟨ψN, hψN_cont, hψN_fac⟩ := ih
      have hfibers : ∀ s t : I, τ s = τ t →
          truncSignatureCurve γ (N + 1) s = truncSignatureCurve γ (N + 1) t := by
        suffices hle : ∀ s t : I, s ≤ t → τ s = τ t →
            truncSignatureCurve γ (N + 1) s = truncSignatureCurve γ (N + 1) t by
          intro s t hτ_eq
          rcases le_total s t with hst | hts
          · exact hle s t hst hτ_eq
          · exact (hle t s hts hτ_eq.symm).symm
        intro s t hst hτ_eq
        have hstep : truncPathSignature γ (N + 1) s t = 1 := by
          rw [truncPathSignature_eq_one_iff (N + 1) hst]
          intro w hw1 hwN1
          rcases Nat.lt_or_eq_of_le hwN1 with hwN | hw_eq
          · have hN_eq : truncSignatureCurve γ N s = truncSignatureCurve γ N t := by
              rw [congrFun hψN_fac s, congrFun hψN_fac t, Function.comp_apply, Function.comp_apply,
                hτ_eq]
            have hmulN := truncPathSignature_mul hγ N 0 s t
            change truncSignatureCurve γ N t =
              truncSignatureCurve γ N s * truncPathSignature γ N s t at hmulN
            rw [← hN_eq] at hmulN
            have h1N : truncPathSignature γ N s t = 1 :=
              (isUnit_truncPathSignature γ N 0 s).mul_left_cancel
                (hmulN.symm.trans (mul_one _).symm)
            exact (truncPathSignature_eq_one_iff N hst).mp h1N w hw1 (Nat.lt_succ_iff.mp hwN)
          · induction w using List.reverseRecOn with
            | nil => simp at hw1
            | append_singleton w' j _ =>
                simp only [List.length_append, List.length_singleton,
                  Nat.add_right_cancel_iff] at hw_eq
                exact sigWordLe_append_singleton_eq_zero_of_fiber hγ hτ_cont hψ_cont hfac
                  hψN_cont hψN_fac hst hτ_eq w' hw_eq.le j
        have hmul := truncPathSignature_mul hγ (N + 1) 0 s t
        change truncSignatureCurve γ (N + 1) t =
          truncSignatureCurve γ (N + 1) s * truncPathSignature γ (N + 1) s t at hmul
        rw [hmul, hstep, mul_one]
      exact exists_continuous_factor_of_continuousLinearEquiv
        (TruncatedTensorAlgebra.continuousLinearEquivWordIndex d (N + 1))
        hτ_cont (continuous_truncSignatureCurve hγ (N + 1)) hfibers

/-- Every truncated signature curve `t ↦ Sig^{\le N}_{0, t}(γ)` of a continuous bounded-variation
tree-like path `γ` is itself tree-like. -/
theorem isTreeLikePath_truncSignatureCurve {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) (htree : IsTreeLikePath γ) (N : ℕ) :
    IsTreeLikePath (truncSignatureCurve γ N) := by
  obtain ⟨T, _, _, τ, ψ, hτ_cont, hτ_closed, hψ_cont, hfac⟩ := htree
  obtain ⟨ψN, hψN_cont, hψN_fac⟩ :=
    exists_continuous_factor_truncSignatureCurve_of_isTreeLikePath hγ hτ_cont hψ_cont hfac N
  exact IsTreeLikePath.of_compactTree hτ_cont hτ_closed hψN_cont hψN_fac

/-- **Tree-likeness of the full signature curve** (Proposition 3.5): if `γ : [0, 1] → ℝ^d` is
continuous of bounded variation and
factors continuously over a continuous loop `τ : [0, 1] → T` in a compact metric tree `T`, then
the full signature curve `t ↦ Sig_{0, t}(γ) ∈ T((ℝ^d))` also factors continuously over `τ`. -/
theorem exists_continuous_factor_signatureCurve_of_isTreeLikePath {T : Type}
    [MetricSpace T] [IsCompactTree T] {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) {τ : I → T} (hτ_cont : Continuous τ)
    {ψ : T → EuclideanSpace ℝ (Fin d)} (hψ_cont : Continuous ψ) (hfac : γ = ψ ∘ τ) :
    ∃ ψInf : T → ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)),
      Continuous ψInf ∧ signatureCurve γ = ψInf ∘ τ := by
  choose ψN hψN_cont hψN_fac using fun N : ℕ ↦
    exists_continuous_factor_truncSignatureCurve_of_isTreeLikePath hγ hτ_cont hψ_cont hfac N
  let ψInf : T → ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ ⟨fun n ↦ (ψN n x).coeff (Fin.last n)⟩
  have hψInf_cont : Continuous ψInf := by
    rw [ExtendedTensorAlgebra.continuous_iff_continuous_coeff]
    intro n
    exact (TruncatedTensorAlgebra.continuous_coeff (Fin.last n)).comp (hψN_cont n)
  refine ⟨ψInf, hψInf_cont, funext fun t ↦ ?_⟩
  ext n
  have hcoeff : (truncSignatureCurve γ n t).coeff (Fin.last n) = (ψN n (τ t)).coeff (Fin.last n) :=
    congrArg (fun a : TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) n ↦
      a.coeff (Fin.last n)) (congrFun (hψN_fac n) t)
  exact hcoeff

/-- The full signature curve `t ↦ Sig_{0, t}(γ)` of any continuous bounded-variation tree-like
path `γ` is tree-like in `T((ℝ^d))`. -/
theorem isTreeLikePath_signatureCurve {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) (htree : IsTreeLikePath γ) :
    IsTreeLikePath (signatureCurve γ) := by
  obtain ⟨T, _, _, τ, ψ, hτ_cont, hτ_closed, hψ_cont, hfac⟩ := htree
  obtain ⟨ψInf, hψInf_cont, hψInf_fac⟩ :=
    exists_continuous_factor_signatureCurve_of_isTreeLikePath hγ hτ_cont hψ_cont hfac
  exact IsTreeLikePath.of_compactTree hτ_cont hτ_closed hψInf_cont hψInf_fac

/-- **Forward direction of Hambly–Lyons uniqueness** (Theorem 5.1): every
continuous bounded-variation tree-like path `γ : [0, 1] → ℝ^d` has trivial total signature
`Sig_{0, 1}(γ) = 1`. -/
theorem pathSignature_eq_one_of_isTreeLikePath {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) (htree : IsTreeLikePath γ) :
    pathSignature γ 0 1 = 1 := by
  rw [← signatureCurve_one γ, ← signatureCurve_zero γ]
  exact (isTreeLikePath_signatureCurve hγ htree).endpoints_eq.symm

end Papers.arxiv_2609_12283
