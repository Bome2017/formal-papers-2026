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

public import PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensor
public import PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensorTopology
public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Papers.arxiv_2609_12283.StieltjesIntegral

/-!
# Iterated Stieltjes Signatures, Chen's Identity, Reparametrization, and Stone–Weierstrass

This module formalizes iterated Riemann–Stieltjes signature components, the extended and
truncated path signatures, the signature curve, and their foundational algebraic and analytic
properties for continuous paths of bounded variation in Euclidean space, working in Lean with
standard axioms.

## Main declarations

- `coordPath`, `isContBVOn_coordPath`: continuous extension of coordinate projections to `ℝ`.
- `sigWordLe`, `sigWordLe_nil`, `sigWordLe_append_singleton`, `sigWordLe_singleton`,
  `sigWordLe_self`, `isContBVOn_sigWordLe`: recursive iterated Stieltjes signature components
  and their continuous bounded-variation regularity.
- `sigWordLe_mul_sigWordLe`: the shuffle (Leibniz) product identity for iterated integrals.
- `sigWordLe_wordConv`, `pathSignatureLe`, `pathSignature`, `pathSignature_mul`,
  `isUnit_pathSignature`, `pathSignature_symm`, `truncPathSignature`, `truncPathSignature_mul`:
  deconcatenation convolution and Chen's identity for all `r, s, t ∈ [0, 1]` and all truncation
  levels.
- `signatureCurve`, `truncSignatureCurve`, `continuous_signatureCurve`,
  `continuous_truncSignatureCurve`, `pathSignature_comp_reparam`: continuity of the signature
  curve and invariance under continuous monotone reparametrizations.
- `signatureRange`, `isCompact_signatureRange`, `signatureWordDualSubalgebra`,
  `signatureWordDualSubalgebra_topologicalClosure_eq_top`,
  `exists_mem_wordDualSubmodule_norm_sub_lt`, `exists_wordDualSubmodule_stieltjesIntegral`:
  Stone–Weierstrass uniform density of linear functionals on the signature range and the linear
  one-form integration lemma.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Coordinate projections and iterated Stieltjes signature components -/

/-- Continuous extension to `ℝ` of the `i`-th coordinate of a path
`γ : I → EuclideanSpace ℝ (Fin d)` by clamping outside `[0, 1]`. -/
@[expose] noncomputable def coordPath {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) : ℝ :=
  Set.IccExtend zero_le_one (fun s : I ↦ γ s i) t

theorem coordPath_def {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordPath γ i = Set.IccExtend zero_le_one (fun s : I ↦ γ s i) := rfl

@[simp]
theorem coordPath_apply_Icc {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    coordPath γ i t = γ ⟨t, ht⟩ i :=
  Set.IccExtend_of_mem zero_le_one (fun s : I ↦ γ s i) ht

theorem coordPath_coe {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : I) :
    coordPath γ i t = γ t i :=
  coordPath_apply_Icc γ i t.2

/-- Every coordinate projection `coordPath γ i` of a continuous bounded-variation path `γ` on `I`
is continuous of bounded variation on any closed interval `[a, b]`. -/
theorem isContBVOn_coordPath {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    (i : Fin d) (a b : ℝ) :
    IsContBVOn (coordPath γ i) a b := by
  have hi := hγ.coord i
  rw [isContBVOn_iff]
  refine ⟨hi.continuous.Icc_extend'.continuousOn, ?_⟩
  have hle : eVariationOn (coordPath γ i) (Set.Icc a b) ≤
      eVariationOn (fun s : I ↦ γ s i) Set.univ := by
    apply iSup_le
    rintro ⟨n, u, hu, _⟩
    let v : ℕ → I := fun k ↦ Set.projIcc 0 1 zero_le_one (u k)
    have hv : Monotone v := fun j k hjk ↦ Set.monotone_projIcc zero_le_one (hu hjk)
    calc
      ∑ k ∈ Finset.range n, edist (coordPath γ i (u (k + 1))) (coordPath γ i (u k))
        = ∑ k ∈ Finset.range n, edist (γ (v (k + 1)) i) (γ (v k) i) := rfl
      _ ≤ eVariationOn (fun s : I ↦ γ s i) Set.univ :=
          eVariationOn.sum_le (f := fun s : I ↦ γ s i) hv fun _ ↦ Set.mem_univ _
  exact ne_top_of_le_ne_top hi.boundedVariationOn hle

/-- Structural recursion helper for iterated Stieltjes signature components indexed by a
reversed word. -/
@[expose] noncomputable def sigWordLeRev {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) :
    List (Fin d) → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | i :: wr, s, t => stieltjesIntegral (fun u ↦ sigWordLeRev γ wr s u) (coordPath γ i) s t

/-- Iterated Riemann–Stieltjes signature component `S^w_{s, t}(γ)` for `s ≤ t`, defined
recursively by right-appending letters to the word `w : List (Fin d)`. -/
@[expose] noncomputable def sigWordLe {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (w : List (Fin d)) (s t : ℝ) : ℝ :=
  sigWordLeRev γ w.reverse s t

@[simp]
theorem sigWordLe_nil {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    sigWordLe γ [] s t = 1 := rfl

@[simp]
theorem sigWordLe_append_singleton {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (w : List (Fin d)) (i : Fin d) (s t : ℝ) :
    sigWordLe γ (w ++ [i]) s t =
      stieltjesIntegral (fun u ↦ sigWordLe γ w s u) (coordPath γ i) s t := by
  simp [sigWordLe, sigWordLeRev]

/-- First-level signature components compute coordinate increments `γ^i_t - γ^i_s`. -/
theorem sigWordLe_singleton {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    (i : Fin d) {s t : ℝ} (hst : s ≤ t) :
    sigWordLe γ [i] s t = coordPath γ i t - coordPath γ i s := by
  have hcons : ([i] : List (Fin d)) = [] ++ [i] := rfl
  rw [hcons, sigWordLe_append_singleton]
  simpa using stieltjesIntegral_one_left hst (isContBVOn_coordPath hγ i s t)

/-- Every non-empty word signature component vanishes on a degenerate interval `[s, s]`. -/
@[simp]
theorem sigWordLe_self {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    {w : List (Fin d)} (hw : w ≠ []) (s : ℝ) :
    sigWordLe γ w s s = 0 := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton w' i _ =>
    rw [sigWordLe_append_singleton, stieltjesIntegral_self]

/-- As a function of the right endpoint `t`, `sigWordLe γ w s t` is continuous of bounded
variation on `[s, b]` whenever `s ≤ b`. -/
theorem isContBVOn_sigWordLe {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    (w : List (Fin d)) {s b : ℝ} (hsb : s ≤ b) :
    IsContBVOn (fun t ↦ sigWordLe γ w s t) s b := by
  induction w using List.reverseRecOn with
  | nil => simpa using IsContBVOn.const 1 s b
  | append_singleton w' i ih =>
    have heq : (fun t ↦ sigWordLe γ (w' ++ [i]) s t) =
        fun t ↦ stieltjesIntegral (fun u ↦ sigWordLe γ w' s u) (coordPath γ i) s t :=
      funext fun t ↦ sigWordLe_append_singleton γ w' i s t
    rw [heq]
    exact isContBVOn_stieltjesIntegral hsb ih.continuousOn (isContBVOn_coordPath hγ i s b)

/-! ### Shuffle product and deconcatenation identities for iterated integrals -/

private lemma stieltjesIntegral_zero_left (g : ℝ → ℝ) (a b : ℝ) :
    stieltjesIntegral (fun _ ↦ 0) g a b = 0 := by
  have h := stieltjesIntegral_smul_left 0 (fun _ ↦ (0 : ℝ)) g a b
  simpa using h

private lemma stieltjesIntegral_list_sum_left {α : Type*} (L : List α)
    (f : α → ℝ → ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ L, ContinuousOn (f x) (Set.Icc a b)) :
    stieltjesIntegral (fun t ↦ (L.map (fun x ↦ f x t)).sum) g a b =
      (L.map (fun x ↦ stieltjesIntegral (f x) g a b)).sum := by
  induction L with
  | nil => simp [stieltjesIntegral_zero_left]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : ContinuousOn (f x) (Set.Icc a b) := hf x (List.mem_cons_self ..)
    have hxs : ContinuousOn (fun t ↦ (xs.map (fun y ↦ f y t)).sum) (Set.Icc a b) := by
      clear ih
      induction xs with
      | nil => exact continuousOn_const
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        exact (hf y (by simp)).add
          (ihy fun z hz ↦ hf z (by simp at hz ⊢; tauto))
    rw [stieltjesIntegral_add_left hx hxs, ih fun z hz ↦ hf z (List.mem_cons_of_mem x hz)]

/-- **Shuffle (Leibniz) product identity**: the product of two iterated Stieltjes signature
components over `[s, t]` equals the sum of signature components over all shuffles of the two
words. -/
theorem sigWordLe_mul_sigWordLe {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {s t : ℝ} (hst : s ≤ t) (u v : List (Fin d)) :
    sigWordLe γ u s t * sigWordLe γ v s t =
      List.shufSum (fun w ↦ sigWordLe γ w s t) u v := by
  suffices hmain : ∀ n : ℕ, ∀ u v : List (Fin d), u.length + v.length = n →
      ∀ t : ℝ, s ≤ t →
        sigWordLe γ u s t * sigWordLe γ v s t =
          List.shufSum (fun w ↦ sigWordLe γ w s t) u v from
    hmain (u.length + v.length) u v rfl t hst
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen t hst
    rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
    · simp
    rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
    · simp
    simp only [List.concat_eq_append] at hlen ⊢
    have hu : u' ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])
    have hv : v' ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b [])
    have hIu : IsContBVOn (fun x ↦ sigWordLe γ (u' ++ [a]) s x) s t :=
      isContBVOn_sigWordLe hγ (u' ++ [a]) hst
    have hIv : IsContBVOn (fun x ↦ sigWordLe γ (v' ++ [b]) s x) s t :=
      isContBVOn_sigWordLe hγ (v' ++ [b]) hst
    have hGu : IsContBVOn (fun x ↦ sigWordLe γ u' s x) s t :=
      isContBVOn_sigWordLe hγ u' hst
    have hGv : IsContBVOn (fun x ↦ sigWordLe γ v' s x) s t :=
      isContBVOn_sigWordLe hγ v' hst
    have hibp := stieltjesIntegral_add_symm hst hIu hIv
    rw [sigWordLe_self γ hu s, sigWordLe_self γ hv s, zero_mul, sub_zero] at hibp
    have hterm1 :
        stieltjesIntegral (fun x ↦ sigWordLe γ (u' ++ [a]) s x)
          (fun x ↦ sigWordLe γ (v' ++ [b]) s x) s t =
        List.shufSum (fun w ↦ sigWordLe γ (w ++ [b]) s t) (u' ++ [a]) v' := by
      rw [stieltjesIntegral_stieltjesIntegral hst hIu.continuousOn hGv.continuousOn
        (isContBVOn_coordPath hγ b s t)
        (fun x _ ↦ sigWordLe_append_singleton γ v' b s x)]
      have hcongr :
          stieltjesIntegral
            (fun x ↦ sigWordLe γ (u' ++ [a]) s x * sigWordLe γ v' s x)
            (coordPath γ b) s t =
          stieltjesIntegral
            (fun x ↦ List.shufSum (fun w ↦ sigWordLe γ w s x) (u' ++ [a]) v')
            (coordPath γ b) s t :=
        stieltjesIntegral_congr_left fun x hx ↦
          ih ((u' ++ [a]).length + v'.length) (by simp at hlen ⊢; omega)
            (u' ++ [a]) v' rfl x hx.1
      rw [hcongr]
      simp only [List.shufSum_def]
      rw [stieltjesIntegral_list_sum_left _ _ fun w _ ↦
        (isContBVOn_sigWordLe hγ w hst).continuousOn]
      simp
    have hterm2 :
        stieltjesIntegral (fun x ↦ sigWordLe γ (v' ++ [b]) s x)
          (fun x ↦ sigWordLe γ (u' ++ [a]) s x) s t =
        List.shufSum (fun w ↦ sigWordLe γ (w ++ [a]) s t) u' (v' ++ [b]) := by
      rw [stieltjesIntegral_stieltjesIntegral hst hIv.continuousOn hGu.continuousOn
        (isContBVOn_coordPath hγ a s t)
        (fun x _ ↦ sigWordLe_append_singleton γ u' a s x)]
      have hcongr :
          stieltjesIntegral
            (fun x ↦ sigWordLe γ (v' ++ [b]) s x * sigWordLe γ u' s x)
            (coordPath γ a) s t =
          stieltjesIntegral
            (fun x ↦ List.shufSum (fun w ↦ sigWordLe γ w s x) u' (v' ++ [b]))
            (coordPath γ a) s t :=
        stieltjesIntegral_congr_left fun x hx ↦ by
          rw [mul_comm]
          exact ih (u'.length + (v' ++ [b]).length) (by simp at hlen ⊢; omega)
            u' (v' ++ [b]) rfl x hx.1
      rw [hcongr]
      simp only [List.shufSum_def]
      rw [stieltjesIntegral_list_sum_left _ _ fun w _ ↦
        (isContBVOn_sigWordLe hγ w hst).continuousOn]
      simp
    rw [← hibp, hterm1, hterm2, List.shufSum_append_singleton, add_comm]

private lemma wordSplits_append_singleton {α : Type*} (w : List α) (a : α) :
    List.wordSplits (w ++ [a]) =
      (List.wordSplits w).map (fun p ↦ (p.1, p.2 ++ [a])) ++ [(w ++ [a], [])] := by
  induction w with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, List.wordSplits_cons, ih, List.map_append, List.map_cons,
      List.map_map, Function.comp_def, List.map_nil]

private lemma wordConv_append_singleton {α : Type*} (f g : List α → ℝ) (w : List α) (a : α) :
    List.wordConv f g (w ++ [a]) =
      ((List.wordSplits w).map (fun p ↦ f p.1 * g (p.2 ++ [a]))).sum + f (w ++ [a]) * g [] := by
  simp [List.wordConv_def, wordSplits_append_singleton, List.map_map, Function.comp_def]

/-- **Deconcatenation convolution identity (ordered Chen identity)**: for `r ≤ s ≤ t`,
`S^w_{r, t}(γ) = ∑_{w = u v} S^u_{r, s}(γ) S^v_{s, t}(γ)`. -/
theorem sigWordLe_wordConv {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) (w : List (Fin d)) :
    sigWordLe γ w r t =
      List.wordConv (fun u ↦ sigWordLe γ u r s) (fun v ↦ sigWordLe γ v s t) w := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w' i ih =>
    rw [sigWordLe_append_singleton,
      ← stieltjesIntegral_add_adjacent hrs hst
        (isContBVOn_sigWordLe hγ w' (hrs.trans hst)).continuousOn
        (isContBVOn_coordPath hγ i r t),
      ← sigWordLe_append_singleton, wordConv_append_singleton, sigWordLe_nil, mul_one, add_comm]
    congr 1
    have hcongr :
        stieltjesIntegral (fun u ↦ sigWordLe γ w' r u) (coordPath γ i) s t =
        stieltjesIntegral
          (fun u ↦ ((List.wordSplits w').map
            (fun p ↦ sigWordLe γ p.1 r s * sigWordLe γ p.2 s u)).sum)
          (coordPath γ i) s t :=
      stieltjesIntegral_congr_left fun u hu ↦ ih hu.1
    rw [hcongr,
      stieltjesIntegral_list_sum_left (List.wordSplits w')
        (fun p u ↦ sigWordLe γ p.1 r s * sigWordLe γ p.2 s u)
        fun p _ ↦ continuousOn_const.mul (isContBVOn_sigWordLe hγ p.2 hst).continuousOn]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    rw [stieltjesIntegral_smul_left, sigWordLe_append_singleton]

/-! ### Extended and truncated path signatures and Chen's identity -/

/-- The time-indexed extended path signature `Sig_{s, t}(γ) ∈ T((ℝ^d))` for `s ≤ t`, assembled
from its word coordinates `sigWordLe γ w s t` in the standard basis of `ℝ^d`. -/
@[expose] noncomputable def pathSignatureLe {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (s t : ℝ) :
    ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) :=
  ExtendedTensorAlgebra.ofWordFun (EuclideanSpace.stdBasis d) (fun w ↦ sigWordLe γ w s t)

@[simp]
theorem wordCoordLinearMap_pathSignatureLe {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (w : List (Fin d)) (s t : ℝ) :
    ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) w
        (pathSignatureLe γ s t) =
      sigWordLe γ w s t :=
  ExtendedTensorAlgebra.wordCoordLinearMap_ofWordFun (EuclideanSpace.stdBasis d) _ w

theorem counitAlgHom_pathSignatureLe {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    (pathSignatureLe γ s t).counitAlgHom = 1 := by
  rw [← ExtendedTensorAlgebra.wordCoordLinearMap_nil (EuclideanSpace.stdBasis d),
    wordCoordLinearMap_pathSignatureLe, sigWordLe_nil]

@[simp]
theorem pathSignatureLe_self {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    pathSignatureLe γ s s = 1 := by
  rw [ExtendedTensorAlgebra.ext_wordCoord_iff (EuclideanSpace.stdBasis d)]
  intro w
  rw [wordCoordLinearMap_pathSignatureLe]
  rcases eq_or_ne w [] with rfl | hw
  · rw [sigWordLe_nil, ExtendedTensorAlgebra.wordCoordLinearMap_one_nil]
  · rw [sigWordLe_self γ hw, ExtendedTensorAlgebra.wordCoordLinearMap_one_of_ne_nil _ hw]

/-- Ordered Chen multiplicativity for `pathSignatureLe` when `r ≤ s ≤ t`. -/
theorem pathSignatureLe_mul {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    pathSignatureLe γ r t = pathSignatureLe γ r s * pathSignatureLe γ s t := by
  rw [ExtendedTensorAlgebra.ext_wordCoord_iff (EuclideanSpace.stdBasis d)]
  intro w
  rw [wordCoordLinearMap_pathSignatureLe, ExtendedTensorAlgebra.wordCoordLinearMap_mul]
  simp only [wordCoordLinearMap_pathSignatureLe]
  exact sigWordLe_wordConv hγ hrs hst w

/-- The path signature `Sig_{s, t}(γ) ∈ T((ℝ^d))` for arbitrary `s, t ∈ [0, 1]`, defined as
`pathSignatureLe γ s t` when `s ≤ t` and as `Sig_{t, s}(γ)⁻¹` when `t < s`. -/
@[expose] noncomputable def pathSignature {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (s t : I) :
    ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) :=
  if (s : ℝ) ≤ (t : ℝ) then pathSignatureLe γ s t
  else ((ExtendedTensorAlgebra.unitOfCounitOne (counitAlgHom_pathSignatureLe γ t s))⁻¹ :
    (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))ˣ).val

theorem pathSignature_of_le {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) {s t : I} (hst : s ≤ t) :
    pathSignature γ s t = pathSignatureLe γ s t :=
  ite_eq_left_iff.mpr fun h ↦ absurd hst h

theorem pathSignature_of_gt {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) {s t : I} (hts : t < s) :
    pathSignature γ s t =
      ((ExtendedTensorAlgebra.unitOfCounitOne (counitAlgHom_pathSignatureLe γ t s))⁻¹ :
        (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))ˣ).val :=
  ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.coe_le_coe.mp h) (not_le.mpr hts)

@[simp]
theorem pathSignature_self {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s : I) :
    pathSignature γ s s = 1 := by
  rw [pathSignature_of_le γ le_rfl, pathSignatureLe_self]

/-- Reversing the endpoints of `pathSignature` yields the multiplicative inverse in `T((ℝ^d))`. -/
@[simp]
theorem pathSignature_symm {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s t : I) :
    pathSignature γ s t * pathSignature γ t s = 1 := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [pathSignature_of_le γ hst.le, pathSignature_of_gt γ hst]
    exact (ExtendedTensorAlgebra.unitOfCounitOne (counitAlgHom_pathSignatureLe γ s t)).val_inv
  · simp
  · rw [pathSignature_of_gt γ hts, pathSignature_of_le γ hts.le]
    exact (ExtendedTensorAlgebra.unitOfCounitOne (counitAlgHom_pathSignatureLe γ t s)).inv_val

theorem counitAlgHom_pathSignature {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s t : I) :
    (pathSignature γ s t).counitAlgHom = 1 := by
  have h := congrArg ExtendedTensorAlgebra.counitAlgHom (pathSignature_symm γ s t)
  rw [map_mul, map_one] at h
  rcases le_total s t with hst | hts
  · rw [pathSignature_of_le γ hst, counitAlgHom_pathSignatureLe]
  · rw [pathSignature_of_le γ hts, counitAlgHom_pathSignatureLe, mul_one] at h
    exact h

/-- Every path signature `pathSignature γ s t` is invertible in `T((ℝ^d))`. -/
theorem isUnit_pathSignature {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (s t : I) :
    IsUnit (pathSignature γ s t) := by
  rw [ExtendedTensorAlgebra.isUnit_iff_isUnit_counit, counitAlgHom_pathSignature]
  exact isUnit_one

/-- **Chen's identity**: for all `r, s, t ∈ [0, 1]`,
`Sig_{r, t}(γ) = Sig_{r, s}(γ) * Sig_{s, t}(γ)`. -/
theorem pathSignature_mul {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    (r s t : I) :
    pathSignature γ r t = pathSignature γ r s * pathSignature γ s t := by
  have hord : ∀ {a b c : I}, a ≤ b → b ≤ c →
      pathSignature γ a c = pathSignature γ a b * pathSignature γ b c := by
    intro a b c hab hbc
    rw [pathSignature_of_le γ (hab.trans hbc), pathSignature_of_le γ hab,
      pathSignature_of_le γ hbc]
    exact pathSignatureLe_mul hγ hab hbc
  rcases le_total r s with hrs | hsr <;> rcases le_total s t with hst | hts
  · exact hord hrs hst
  · rcases le_total r t with hrt | htr
    · calc
        pathSignature γ r t = pathSignature γ r t * 1 := (mul_one _).symm
        _ = pathSignature γ r t * (pathSignature γ t s * pathSignature γ s t) := by
            rw [pathSignature_symm]
        _ = (pathSignature γ r t * pathSignature γ t s) * pathSignature γ s t :=
            (mul_assoc _ _ _).symm
        _ = pathSignature γ r s * pathSignature γ s t := by rw [← hord hrt hts]
    · calc
        pathSignature γ r t
          = pathSignature γ r t * (pathSignature γ t s * pathSignature γ s t) := by
            rw [pathSignature_symm, mul_one]
        _ = pathSignature γ r t * ((pathSignature γ t r * pathSignature γ r s) *
              pathSignature γ s t) := by rw [← hord htr hrs]
        _ = (pathSignature γ r t * pathSignature γ t r) *
              (pathSignature γ r s * pathSignature γ s t) := by simp only [mul_assoc]
        _ = pathSignature γ r s * pathSignature γ s t := by rw [pathSignature_symm, one_mul]
  · rcases le_total r t with hrt | htr
    · calc
        pathSignature γ r t = 1 * pathSignature γ r t := (one_mul _).symm
        _ = (pathSignature γ r s * pathSignature γ s r) * pathSignature γ r t := by
            rw [pathSignature_symm]
        _ = pathSignature γ r s * (pathSignature γ s r * pathSignature γ r t) :=
            mul_assoc _ _ _
        _ = pathSignature γ r s * pathSignature γ s t := by rw [← hord hsr hrt]
    · calc
        pathSignature γ r t
          = (pathSignature γ r s * pathSignature γ s r) * pathSignature γ r t := by
            rw [pathSignature_symm, one_mul]
        _ = (pathSignature γ r s * (pathSignature γ s t * pathSignature γ t r)) *
              pathSignature γ r t := by rw [← hord hst htr]
        _ = (pathSignature γ r s * pathSignature γ s t) *
              (pathSignature γ t r * pathSignature γ r t) := by simp only [mul_assoc]
        _ = pathSignature γ r s * pathSignature γ s t := by rw [pathSignature_symm, mul_one]
  · calc
      pathSignature γ r t
        = (pathSignature γ r t * (pathSignature γ t s *
            (pathSignature γ s r * pathSignature γ r s))) * pathSignature γ s t := by
          rw [pathSignature_symm, mul_one, mul_assoc, pathSignature_symm, mul_one]
      _ = ((pathSignature γ r t * (pathSignature γ t s * pathSignature γ s r)) *
            pathSignature γ r s) * pathSignature γ s t := by
          simp only [mul_assoc]
      _ = ((pathSignature γ r t * pathSignature γ t r) * pathSignature γ r s) *
            pathSignature γ s t := by
          rw [← hord hts hsr]
      _ = pathSignature γ r s * pathSignature γ s t := by
          rw [pathSignature_symm, one_mul]

/-- The level-`N` truncated path signature `Sig^{\le N}_{s, t}(γ) ∈ T^{(N)}(ℝ^d)`. -/
@[expose] noncomputable def truncPathSignature {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (s t : I) :
    TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N :=
  (pathSignature γ s t).truncateAlgHom N

@[simp]
theorem truncPathSignature_self {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (N : ℕ) (s : I) :
    truncPathSignature γ N s s = 1 := by
  simp [truncPathSignature]

@[simp]
theorem truncPathSignature_symm {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (N : ℕ) (s t : I) :
    truncPathSignature γ N s t * truncPathSignature γ N t s = 1 := by
  rw [truncPathSignature, truncPathSignature, ← map_mul, pathSignature_symm, map_one]

/-- Every truncated path signature is invertible in `T^{(N)}(ℝ^d)`. -/
theorem isUnit_truncPathSignature {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (N : ℕ) (s t : I) :
    IsUnit (truncPathSignature γ N s t) :=
  (isUnit_pathSignature γ s t).map (ExtendedTensorAlgebra.truncateAlgHom N)

/-- **Truncated Chen's identity**: for all `N : ℕ` and all `r, s, t ∈ [0, 1]`,
`Sig^{\le N}_{r, t}(γ) = Sig^{\le N}_{r, s}(γ) * Sig^{\le N}_{s, t}(γ)`. -/
theorem truncPathSignature_mul {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    (N : ℕ) (r s t : I) :
    truncPathSignature γ N r t = truncPathSignature γ N r s * truncPathSignature γ N s t := by
  rw [truncPathSignature, pathSignature_mul hγ r s t, map_mul]
  rfl

/-! ### Signature curve and reparametrization invariance -/

/-- The signature curve `t ↦ Γ_t := Sig_{0, t}(γ) ∈ T((ℝ^d))` on `[0, 1]`. -/
@[expose] noncomputable def signatureCurve {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (t : I) :
    ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) :=
  pathSignature γ 0 t

/-- The level-`N` truncated signature curve `t ↦ Sig^{\le N}_{0, t}(γ) ∈ T^{(N)}(ℝ^d)`. -/
@[expose] noncomputable def truncSignatureCurve {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (t : I) :
    TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N :=
  truncPathSignature γ N 0 t

theorem signatureCurve_zero {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) :
    signatureCurve γ 0 = 1 :=
  pathSignature_self γ 0

@[simp]
theorem signatureCurve_one {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) :
    signatureCurve γ 1 = pathSignature γ 0 1 := rfl

@[simp]
theorem signatureCurve_eq_pathSignatureLe {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) (t : I) :
    signatureCurve γ t = pathSignatureLe γ 0 t :=
  pathSignature_of_le γ t.2.1

theorem wordCoordLinearMap_signatureCurve {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d))
    (w : List (Fin d)) (t : I) :
    ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) w (signatureCurve γ t) =
      sigWordLe γ w 0 t := by
  rw [signatureCurve_eq_pathSignatureLe, wordCoordLinearMap_pathSignatureLe]

/-- The signature curve `t ↦ Sig_{0, t}(γ)` of a continuous bounded-variation path is
continuous into `T((ℝ^d))`. -/
@[continuity, fun_prop]
theorem continuous_signatureCurve {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    Continuous (signatureCurve γ) := by
  have heq : signatureCurve γ =
      (ExtendedTensorAlgebra.ofWordFun (EuclideanSpace.stdBasis d)) ∘
        fun t : I ↦ fun w : List (Fin d) ↦ sigWordLe γ w 0 t := by
    funext t
    exact signatureCurve_eq_pathSignatureLe γ t
  rw [heq]
  refine (ExtendedTensorAlgebra.continuous_ofWordFun d).comp (continuous_pi fun w ↦ ?_)
  exact (isContBVOn_sigWordLe hγ w zero_le_one).continuousOn.comp_continuous
    continuous_subtype_val fun t ↦ t.2

/-- The truncated signature curve `t ↦ Sig^{\le N}_{0, t}(γ)` is continuous into `T^{(N)}(ℝ^d)`. -/
@[continuity, fun_prop]
theorem continuous_truncSignatureCurve {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) (N : ℕ) :
    Continuous (truncSignatureCurve γ N) :=
  (ExtendedTensorAlgebra.continuous_truncateAlgHom N).comp (continuous_signatureCurve hγ)

private theorem sigWordLe_comp_reparam_aux {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) {s : I} {φ : I → I}
    (hφ_cont : Continuous φ) (hφ_mono : Monotone φ) (hφ0 : φ 0 = s)
    (w : List (Fin d)) (x : I) :
    sigWordLe (γ ∘ φ) w 0 x = sigWordLe γ w s (φ x) := by
  let φExt : ℝ → ℝ := Set.IccExtend zero_le_one (fun u : I ↦ (φ u : ℝ))
  have hφExt_cont : Continuous φExt := (continuous_subtype_val.comp hφ_cont).Icc_extend'
  have hφExt_mono : Monotone φExt := fun a b hab ↦
    hφ_mono (Set.monotone_projIcc zero_le_one hab)
  have hφExt_apply : ∀ u : I, φExt u = (φ u : ℝ) := fun u ↦
    Set.IccExtend_of_mem zero_le_one (fun v : I ↦ (φ v : ℝ)) u.2
  have hφExt0 : φExt 0 = (s : ℝ) := by
    change φExt (0 : I) = (s : ℝ)
    rw [hφExt_apply, hφ0]
  induction w using List.reverseRecOn generalizing x with
  | nil => simp
  | append_singleton w' i ih =>
    rw [sigWordLe_append_singleton, sigWordLe_append_singleton]
    have hcoord : ∀ u ∈ Set.Icc (0 : ℝ) (x : ℝ),
        coordPath (γ ∘ φ) i u = coordPath γ i (φExt u) := by
      intro u hu
      have huI : u ∈ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right x.2.2 hu
      have h1 : coordPath (γ ∘ φ) i u = γ (φ ⟨u, huI⟩) i :=
        coordPath_apply_Icc (γ ∘ φ) i huI
      have h2 : φExt u = (φ ⟨u, huI⟩ : ℝ) :=
        Set.IccExtend_of_mem zero_le_one (fun v : I ↦ (φ v : ℝ)) huI
      rw [h1, h2, coordPath_coe]
    have hcongrL :
        stieltjesIntegral (fun u ↦ sigWordLe (γ ∘ φ) w' 0 u) (coordPath (γ ∘ φ) i) 0 x =
        stieltjesIntegral ((fun v ↦ sigWordLe γ w' s v) ∘ φExt)
          ((coordPath γ i) ∘ φExt) 0 x := by
      refine (stieltjesIntegral_congr_left fun u hu ↦ ?_).trans
        (stieltjesIntegral_congr_right fun u hu ↦ hcoord u hu)
      have huI : u ∈ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right x.2.2 hu
      have hφu : φExt u = (φ ⟨u, huI⟩ : ℝ) :=
        Set.IccExtend_of_mem zero_le_one (fun v : I ↦ (φ v : ℝ)) huI
      dsimp only [Function.comp_apply]
      rw [hφu]
      exact ih ⟨u, huI⟩
    rw [hcongrL]
    have hsx : (s : ℝ) ≤ (φ x : ℝ) := by
      rw [← hφ0]
      exact Subtype.coe_le_coe.mpr (hφ_mono (Subtype.mk_le_mk.mpr x.2.1))
    exact stieltjesIntegral_comp_monotoneOn x.2.1 hφExt_cont.continuousOn
      (hφExt_mono.monotoneOn _) hφExt0 (hφExt_apply x)
      (isContBVOn_sigWordLe hγ w' hsx).continuousOn
      (isContBVOn_coordPath hγ i s (φ x))

/-- **Reparametrization invariance**: for any continuous monotone reparametrization
`φ : I → I` with `φ 0 = s` and `φ 1 = t` (`s ≤ t`), `Sig_{0, 1}(γ ∘ φ) = Sig_{s, t}(γ)`. -/
theorem pathSignature_comp_reparam {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {s t : I} (hst : s ≤ t) {φ : I → I}
    (hφ_cont : Continuous φ) (hφ_mono : Monotone φ) (hφ0 : φ 0 = s) (hφ1 : φ 1 = t) :
    pathSignature (γ ∘ φ) 0 1 = pathSignature γ s t := by
  rw [pathSignature_of_le (γ ∘ φ) zero_le_one, pathSignature_of_le γ hst,
    ExtendedTensorAlgebra.ext_wordCoord_iff (EuclideanSpace.stdBasis d)]
  intro w
  rw [wordCoordLinearMap_pathSignatureLe, wordCoordLinearMap_pathSignatureLe]
  have h := sigWordLe_comp_reparam_aux hγ hφ_cont hφ_mono hφ0 w 1
  simpa [hφ1] using h

/-! ### Stone–Weierstrass density and linear one-form integration lemma -/

/-- The compact image `Γ([0, 1]) ⊆ T((ℝ^d))` of the signature curve of `γ`. -/
@[expose] noncomputable def signatureRange {d : ℕ} (γ : I → EuclideanSpace ℝ (Fin d)) :
    Set (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  Set.range (signatureCurve γ)

/-- Compactness of `Γ([0, 1])` in `T((ℝ^d))` for a continuous bounded-variation path `γ`. -/
theorem isCompact_signatureRange {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    IsCompact (signatureRange γ) :=
  isCompact_range (continuous_signatureCurve hγ)

private lemma wordDualSubmodule_bilinear_induction {d : ℕ}
    (P : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) →
      Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) → Prop)
    (hbase : ∀ u v : List (Fin d),
      P (ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) u)
        (ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) v))
    (hzero_l : ∀ {ℓ₂},
      ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) → P 0 ℓ₂)
    (hadd_l : ∀ {ℓ₁ ℓ₁' ℓ₂},
      ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      ℓ₁' ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      P ℓ₁ ℓ₂ → P ℓ₁' ℓ₂ → P (ℓ₁ + ℓ₁') ℓ₂)
    (hsmul_l : ∀ (r : ℝ) {ℓ₁ ℓ₂},
      ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      P ℓ₁ ℓ₂ → P (r • ℓ₁) ℓ₂)
    (hzero_r : ∀ {ℓ₁},
      ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) → P ℓ₁ 0)
    (hadd_r : ∀ {ℓ₁ ℓ₂ ℓ₂'},
      ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      ℓ₂' ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      P ℓ₁ ℓ₂ → P ℓ₁ ℓ₂' → P ℓ₁ (ℓ₂ + ℓ₂'))
    (hsmul_r : ∀ (r : ℝ) {ℓ₁ ℓ₂},
      ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) →
      P ℓ₁ ℓ₂ → P ℓ₁ (r • ℓ₂))
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    P ℓ₁ ℓ₂ := by
  induction hℓ₁ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, rfl⟩
    have hu := ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule
      (EuclideanSpace.stdBasis d) u
    induction hℓ₂ using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨v, rfl⟩
      exact hbase u v
    | zero => exact hzero_r hu
    | add _ _ hy₁ hy₂ ihy₁ ihy₂ => exact hadd_r hu hy₁ hy₂ ihy₁ ihy₂
    | smul r _ hy ihy => exact hsmul_r r hu hy ihy
  | zero => exact hzero_l hℓ₂
  | add _ _ hx₁ hx₂ ihx₁ ihx₂ => exact hadd_l hx₁ hx₂ hℓ₂ ihx₁ ihx₂
  | smul r _ hx ihx => exact hsmul_l r hx hℓ₂ ihx

private lemma list_sum_mem_wordDualSubmodule {d : ℕ} {α : Type*} (L : List α)
    (f : α → Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))))
    (hf : ∀ x ∈ L, f x ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    (L.map f).sum ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) := by
  induction L with
  | nil => exact Submodule.zero_mem _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Submodule.add_mem _ (hf x (List.mem_cons_self ..))
      (ih fun z hz ↦ hf z (List.mem_cons_of_mem x hz))

private lemma exists_mul_wordDualSubmodule_on_signatureCurve {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ∀ t : I, ℓ₁ (signatureCurve γ t) * ℓ₂ (signatureCurve γ t) = ℓ (signatureCurve γ t) := by
  let b := EuclideanSpace.stdBasis d
  refine wordDualSubmodule_bilinear_induction
    (fun L₁ L₂ ↦ ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule b,
      ∀ t : I, L₁ (signatureCurve γ t) * L₂ (signatureCurve γ t) = ℓ (signatureCurve γ t))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hℓ₁ hℓ₂
  · intro u v
    refine ⟨List.shufSum (fun w ↦ ExtendedTensorAlgebra.wordCoordLinearMap b w) u v, ?_, ?_⟩
    · exact list_sum_mem_wordDualSubmodule _ _ fun w _ ↦
        ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule b w
    · intro t
      simp only [wordCoordLinearMap_signatureCurve]
      rw [sigWordLe_mul_sigWordLe hγ t.2.1 u v, List.shufSum_def, List.shufSum_def]
      induction List.shuffleWords u v with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
        rw [wordCoordLinearMap_signatureCurve]
  · intro _ _; exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
  · rintro _ _ _ _ _ _ ⟨ℓ, hℓ, h1⟩ ⟨ℓ', hℓ', h2⟩
    refine ⟨ℓ + ℓ', Submodule.add_mem _ hℓ hℓ', fun t ↦ ?_⟩
    simp only [LinearMap.add_apply, add_mul, h1 t, h2 t]
  · rintro r _ _ _ _ ⟨ℓ, hℓ, h1⟩
    refine ⟨r • ℓ, Submodule.smul_mem _ r hℓ, fun t ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc, h1 t]
  · intro _ _; exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
  · rintro _ _ _ _ _ _ ⟨ℓ, hℓ, h1⟩ ⟨ℓ', hℓ', h2⟩
    refine ⟨ℓ + ℓ', Submodule.add_mem _ hℓ hℓ', fun t ↦ ?_⟩
    simp only [LinearMap.add_apply, mul_add, h1 t, h2 t]
  · rintro r _ _ _ _ ⟨ℓ, hℓ, h1⟩
    refine ⟨r • ℓ, Submodule.smul_mem _ r hℓ, fun t ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_left_comm, h1 t]

/-- The unital subalgebra of `C(Γ([0, 1]), ℝ)` consisting of restrictions of finite-word linear
functionals in `T((ℝ^d)^*)` to `Γ([0, 1])`. -/
noncomputable def signatureWordDualSubalgebra {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    Subalgebra ℝ C(signatureRange γ, ℝ) where
  carrier := { f : C(signatureRange γ, ℝ) |
    ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ∀ x : signatureRange γ, f x = ℓ x.1 }
  mul_mem' := by
    rintro f₁ f₂ ⟨ℓ₁, hℓ₁, hf₁⟩ ⟨ℓ₂, hℓ₂, hf₂⟩
    obtain ⟨ℓ, hℓ, hmul⟩ := exists_mul_wordDualSubmodule_on_signatureCurve hγ hℓ₁ hℓ₂
    refine ⟨ℓ, hℓ, ?_⟩
    rintro ⟨_, t, rfl⟩
    simp only [ContinuousMap.mul_apply, hf₁ ⟨signatureCurve γ t, ⟨t, rfl⟩⟩,
      hf₂ ⟨signatureCurve γ t, ⟨t, rfl⟩⟩]
    exact hmul t
  one_mem' := by
    refine ⟨ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) [],
      ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule _ [], ?_⟩
    rintro ⟨_, t, rfl⟩
    simp only [ContinuousMap.one_apply, wordCoordLinearMap_signatureCurve, sigWordLe_nil]
  add_mem' := by
    rintro f₁ f₂ ⟨ℓ₁, hℓ₁, hf₁⟩ ⟨ℓ₂, hℓ₂, hf₂⟩
    refine ⟨ℓ₁ + ℓ₂, Submodule.add_mem _ hℓ₁ hℓ₂, fun x ↦ ?_⟩
    simp [hf₁ x, hf₂ x]
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ ↦ rfl⟩
  algebraMap_mem' r := by
    refine ⟨r • ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) [],
      Submodule.smul_mem _ r
        (ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule _ []), ?_⟩
    rintro ⟨_, t, rfl⟩
    change r =
      (r • ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) [])
        (signatureCurve γ t)
    simp only [LinearMap.smul_apply, wordCoordLinearMap_signatureCurve, sigWordLe_nil,
      smul_eq_mul, mul_one]

/-- The subalgebra of restrictions of finite-word linear functionals separates points on
`Γ([0, 1])`. -/
theorem separatesPoints_signatureWordDualSubalgebra {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    (signatureWordDualSubalgebra hγ).SeparatesPoints := by
  intro x y hxy
  have hcoe : (x.1 : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) ≠ y.1 :=
    Subtype.coe_ne_coe.mpr hxy
  have hex : ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ℓ x.1 ≠ ℓ y.1 := by
    by_contra h
    push Not at h
    exact hcoe (ExtendedTensorAlgebra.eq_of_forall_mem_wordDualSubmodule
      (EuclideanSpace.stdBasis d) h)
  obtain ⟨ℓ, hℓ, hsep⟩ := hex
  let f : C(signatureRange γ, ℝ) :=
    ⟨fun z ↦ ℓ z.1,
      ((ExtendedTensorAlgebra.continuous_iff_mem_wordDualSubmodule d ℓ).mpr hℓ).comp
        continuous_subtype_val⟩
  exact ⟨f, ⟨f, ⟨ℓ, hℓ, fun _ ↦ rfl⟩, rfl⟩, hsep⟩

/-- **Stone–Weierstrass theorem on the signature range**: the topological closure of the
subalgebra of restrictions of finite-word linear functionals to `Γ([0, 1])` is all of
`C(Γ([0, 1]), ℝ)`. -/
theorem signatureWordDualSubalgebra_topologicalClosure_eq_top {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    have : CompactSpace (signatureRange γ) :=
      isCompact_iff_compactSpace.mp (isCompact_signatureRange hγ)
    (signatureWordDualSubalgebra hγ).topologicalClosure = ⊤ := by
  have : CompactSpace (signatureRange γ) :=
    isCompact_iff_compactSpace.mp (isCompact_signatureRange hγ)
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (signatureWordDualSubalgebra hγ) (separatesPoints_signatureWordDualSubalgebra hγ)

/-- Uniform `ε`-approximation of any continuous function on `Γ([0, 1])` by the restriction of a
finite-word linear functional in `T((ℝ^d)^*)`. -/
theorem exists_mem_wordDualSubmodule_norm_sub_lt {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    (f : C(signatureRange γ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ∀ x : signatureRange γ, |ℓ x.1 - f x| < ε := by
  have hcomp : CompactSpace (signatureRange γ) :=
    isCompact_iff_compactSpace.mp (isCompact_signatureRange hγ)
  obtain ⟨g, hlt⟩ :=
    @ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (signatureRange γ) _ hcomp (signatureWordDualSubalgebra hγ)
      (separatesPoints_signatureWordDualSubalgebra hγ) f ε hε
  obtain ⟨ℓ, hℓ, hg⟩ := g.2
  refine ⟨ℓ, hℓ, fun x ↦ ?_⟩
  rw [← hg x, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_lt_iff _ hε).mp hlt x

private lemma isContBVOn_wordDualSubmodule_signatureCurve {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ : ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    IsContBVOn (fun t ↦ ℓ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) 0 1 := by
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, rfl⟩
    refine (isContBVOn_sigWordLe hγ w zero_le_one).congr fun t ht ↦ ?_
    have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    rw [hproj, wordCoordLinearMap_signatureCurve]
  | zero => simpa using IsContBVOn.const 0 0 1
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul r x _ hx => simpa using hx.smul r

/-- **Linear one-form lemma**: for any two continuous linear functionals `ℓ₁, ℓ₂ ∈ T((ℝ^d)^*)`,
the Riemann–Stieltjes integral `∫_0^1 ℓ₁(Γ_t) d ℓ₂(Γ_t)` equals `ℓ(Sig_{0, 1}(γ))` for some
`ℓ ∈ T((ℝ^d)^*)` vanishing on `1` (no empty-word component). -/
theorem exists_wordDualSubmodule_stieltjesIntegral {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ℓ 1 = 0 ∧
      stieltjesIntegral
        (fun t ↦ ℓ₁ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t)))
        (fun t ↦ ℓ₂ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) 0 1 =
      ℓ (pathSignature γ 0 1) := by
  let b := EuclideanSpace.stdBasis d
  refine wordDualSubmodule_bilinear_induction
    (fun L₁ L₂ ↦ ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule b,
      ℓ 1 = 0 ∧
      stieltjesIntegral
        (fun t ↦ L₁ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t)))
        (fun t ↦ L₂ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) 0 1 =
      ℓ (pathSignature γ 0 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hℓ₁ hℓ₂
  · intro u v
    induction v using List.reverseRecOn with
    | nil =>
      refine ⟨0, Submodule.zero_mem _, rfl, ?_⟩
      have hconst :
          (fun t ↦ ExtendedTensorAlgebra.wordCoordLinearMap b []
            (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) =
          fun _ ↦ (1 : ℝ) := by
        ext t
        rw [wordCoordLinearMap_signatureCurve, sigWordLe_nil]
      rw [hconst, stieltjesIntegral_const_right, LinearMap.zero_apply]
    | append_singleton v' i _ =>
      let ℓ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
        List.shufSum (fun w ↦ ExtendedTensorAlgebra.wordCoordLinearMap b (w ++ [i])) u v'
      refine ⟨ℓ, ?_, ?_, ?_⟩
      · exact list_sum_mem_wordDualSubmodule _ _ fun w _ ↦
          ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule b (w ++ [i])
      · dsimp [ℓ]
        rw [List.shufSum_def]
        induction List.shuffleWords u v' with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih, add_zero]
          exact ExtendedTensorAlgebra.wordCoordLinearMap_one_of_ne_nil b
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil i []))
      · have hcongrL :
            stieltjesIntegral
              (fun t ↦ ExtendedTensorAlgebra.wordCoordLinearMap b u
                (signatureCurve γ (Set.projIcc 0 1 zero_le_one t)))
              (fun t ↦ ExtendedTensorAlgebra.wordCoordLinearMap b (v' ++ [i])
                (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) 0 1 =
            stieltjesIntegral
              (fun t ↦ sigWordLe γ u 0 t)
              (fun t ↦ sigWordLe γ (v' ++ [i]) 0 t) 0 1 := by
          refine (stieltjesIntegral_congr_left fun t ht ↦ ?_).trans
            (stieltjesIntegral_congr_right fun t ht ↦ ?_)
          · rw [Set.projIcc_of_mem zero_le_one ht, wordCoordLinearMap_signatureCurve]
          · rw [Set.projIcc_of_mem zero_le_one ht, wordCoordLinearMap_signatureCurve]
        rw [hcongrL,
          stieltjesIntegral_stieltjesIntegral zero_le_one
            (isContBVOn_sigWordLe hγ u zero_le_one).continuousOn
            (isContBVOn_sigWordLe hγ v' zero_le_one).continuousOn
            (isContBVOn_coordPath hγ i 0 1)
            (fun t _ ↦ sigWordLe_append_singleton γ v' i 0 t)]
        have hcongrShuf :
            stieltjesIntegral
              (fun t ↦ sigWordLe γ u 0 t * sigWordLe γ v' 0 t)
              (coordPath γ i) 0 1 =
            stieltjesIntegral
              (fun t ↦ List.shufSum (fun w ↦ sigWordLe γ w 0 t) u v')
              (coordPath γ i) 0 1 :=
          stieltjesIntegral_congr_left fun t ht ↦ sigWordLe_mul_sigWordLe hγ ht.1 u v'
        rw [hcongrShuf]
        simp only [List.shufSum_def]
        rw [stieltjesIntegral_list_sum_left _ _ fun w _ ↦
          (isContBVOn_sigWordLe hγ w zero_le_one).continuousOn]
        dsimp [ℓ]
        rw [List.shufSum_def]
        induction List.shuffleWords u v' with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
          congr 1
          change _ = ExtendedTensorAlgebra.wordCoordLinearMap b (w ++ [i]) (signatureCurve γ 1)
          rw [wordCoordLinearMap_signatureCurve, sigWordLe_append_singleton]
          rfl
  · intro _ _
    refine ⟨0, Submodule.zero_mem _, rfl, ?_⟩
    simp [stieltjesIntegral_zero_left]
  · rintro L₁ L₁' L₂ hL₁ hL₁' _ ⟨ℓ, hℓ, h1, hint1⟩ ⟨ℓ', hℓ', h2, hint2⟩
    refine ⟨ℓ + ℓ', Submodule.add_mem _ hℓ hℓ', by simp [h1, h2], ?_⟩
    simp only [LinearMap.add_apply]
    rw [stieltjesIntegral_add_left
      (isContBVOn_wordDualSubmodule_signatureCurve hγ hL₁).continuousOn
      (isContBVOn_wordDualSubmodule_signatureCurve hγ hL₁').continuousOn,
      hint1, hint2]
  · rintro r L₁ L₂ _ _ ⟨ℓ, hℓ, h1, hint⟩
    refine ⟨r • ℓ, Submodule.smul_mem _ r hℓ, by simp [h1], ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [stieltjesIntegral_smul_left, hint]
  · intro _ _
    refine ⟨0, Submodule.zero_mem _, rfl, ?_⟩
    simp [stieltjesIntegral_const_right]
  · rintro L₁ L₂ L₂' hL₁ hL₂ hL₂' ⟨ℓ, hℓ, h1, hint1⟩ ⟨ℓ', hℓ', h2, hint2⟩
    refine ⟨ℓ + ℓ', Submodule.add_mem _ hℓ hℓ', by simp [h1, h2], ?_⟩
    simp only [LinearMap.add_apply]
    rw [stieltjesIntegral_add_right
      (isContBVOn_wordDualSubmodule_signatureCurve hγ hL₁).continuousOn
      (isContBVOn_wordDualSubmodule_signatureCurve hγ hL₂)
      (isContBVOn_wordDualSubmodule_signatureCurve hγ hL₂'),
      hint1, hint2]
  · rintro r L₁ L₂ _ hL₂ ⟨ℓ, hℓ, h1, hint⟩
    refine ⟨r • ℓ, Submodule.smul_mem _ r hℓ, by simp [h1], ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [stieltjesIntegral_smul_right _ _
      (isContBVOn_wordDualSubmodule_signatureCurve hγ hL₂), hint]

end Papers.arxiv_2609_12283
