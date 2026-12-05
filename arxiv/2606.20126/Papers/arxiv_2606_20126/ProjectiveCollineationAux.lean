module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.ProjectiveSpace

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Faure Additive Lift for Injective Orthogonal Collineations

Constructs the additive map `faureRealMap` on `Fin n → ℝ` (`3 ≤ n`) lifting an injective
orthogonality- and `joinLine`-preserving self-map `T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)`
(following Faure's elementary proof of the fundamental theorem of projective geometry). All results
are proved under standard Lean axioms.

## Main declarations

* `IsOrthoCollineation`: structure bundling injectivity, orthogonality preservation, and
  `joinLine` preservation on `ℙ ℝ (Fin n → ℝ)`.
* `exists_notMem_span_two`: existence of a vector outside `span {x, y}` when `3 ≤ n`.
* `faureRealMap`, `faureRealMap_e₀`, `faureRealMap_add`, `faureRealMap_zero`,
  `faureRealMap_ne_zero_and_mk`: the additive vector lift of an `IsOrthoCollineation` `T`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 2, Proposition `\ref{nice}` (lines 598–615), citing C.-A. Faure (`\cite{Fa}`):
  additive lift of an injective collineation of `ℙ ℝ (Fin n → ℝ)` for `3 ≤ n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Projectivization InnerProductSpace
open scoped LinearAlgebra.Projectivization

section CollineationLift

private lemma decomp_mem_sup_span {n : ℕ} {x y z : Fin n → ℝ} (h : z ∈ (ℝ ∙ x) ⊔ (ℝ ∙ y)) :
    ∃ a b : ℝ, a • x + b • y = z := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hvz⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂; exact ⟨a, b, hvz⟩

private lemma exists_orthogonal_compl_fin_sub_two {n : ℕ}
    {p q : ℙ ℝ (Fin n → ℝ)} (hpq : p ≠ q) :
    ∃ (m : ℕ) (s : Fin m → ℙ ℝ (Fin n → ℝ)),
      (∀ i, p.rep ⬝ᵥ (s i).rep = 0) ∧ (∀ i, q.rep ⬝ᵥ (s i).rep = 0) ∧
      (∀ r : ℙ ℝ (Fin n → ℝ), r ∈ joinLine p q ↔ ∀ i, r.rep ⬝ᵥ (s i).rep = 0) := by
  let _ := hpq
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ {WithLp.toLp 2 p.rep, WithLp.toLp 2 q.rep}
  let b := stdOrthonormalBasis ℝ Sᗮ
  have hu_ne : ∀ i, (b i : EuclideanSpace ℝ (Fin n)).ofLp ≠ 0 := fun i h0 ↦ by
    have hb0 : b i = 0 := Subtype.ext (PiLp.ext fun k ↦ congr_fun h0 k)
    have hnorm := b.orthonormal.1 i; rw [hb0, norm_zero] at hnorm; norm_num at hnorm
  let s : Fin (Module.finrank ℝ Sᗮ) → ℙ ℝ (Fin n → ℝ) :=
    fun i ↦ Projectivization.mk ℝ (b i : EuclideanSpace ℝ (Fin n)).ofLp (hu_ne i)
  have hrep_dot : ∀ (v : Fin n → ℝ) (i : Fin (Module.finrank ℝ Sᗮ)),
      v ⬝ᵥ (s i).rep = 0 ↔ ⟪(b i : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 v⟫_ℝ = 0 := by
    intro v i
    have hinner : ⟪(b i : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 v⟫_ℝ =
        v ⬝ᵥ (b i : EuclideanSpace ℝ (Fin n)).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    rw [hinner, dotProduct_comm v (s i).rep,
      dotProduct_comm v (b i : EuclideanSpace ℝ (Fin n)).ofLp]
    exact ⟨fun h ↦ dotProduct_eq_zero_of_mk_eq (s i).rep_ne_zero (hu_ne i) (s i).mk_rep h,
      fun h ↦ dotProduct_eq_zero_of_mk_eq (hu_ne i) (s i).rep_ne_zero (s i).mk_rep.symm h⟩
  refine ⟨Module.finrank ℝ Sᗮ, s,
    fun i ↦ (hrep_dot p.rep i).mpr <|
      (real_inner_comm _ _).trans ((b i).2 _ (Submodule.subset_span (Set.mem_insert _ _))),
    fun i ↦ (hrep_dot q.rep i).mpr <|
      (real_inner_comm _ _).trans ((b i).2 _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))),
    fun r ↦ ?_⟩
  have hspan_b : Submodule.span ℝ (Set.range fun i ↦ (b i : EuclideanSpace ℝ (Fin n))) = Sᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2)) ?_
    have hli : LinearIndependent ℝ fun i ↦ (b i : EuclideanSpace ℝ (Fin n)) :=
      b.orthonormal.linearIndependent.map' Sᗮ.subtype (Submodule.ker_subtype _)
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hmem_S_iff : WithLp.toLp 2 r.rep ∈ S ↔ ∀ i, r.rep ⬝ᵥ (s i).rep = 0 := by
    rw [show WithLp.toLp 2 r.rep ∈ S ↔
        WithLp.toLp 2 r.rep ∈
          (Submodule.span ℝ (Set.range fun i ↦ (b i : EuclideanSpace ℝ (Fin n))))ᗮ by
        rw [hspan_b, Submodule.orthogonal_orthogonal], Submodule.mem_orthogonal]
    refine ⟨fun h i ↦ (hrep_dot r.rep i).mpr (h _ (Submodule.subset_span ⟨i, rfl⟩)),
      fun h w hw ↦ ?_⟩
    induction hw using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact (hrep_dot r.rep i).mp (h i)
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]
  rw [← hmem_S_iff]
  conv_lhs => rw [← r.mk_rep, ← Subspace.mem_submodule_iff _ r.rep_ne_zero]
  rw [submodule_joinLine, Projectivization.submodule_eq p, Projectivization.submodule_eq q]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨a, b₀, hab⟩ := decomp_mem_sup_span hr
    rw [show WithLp.toLp 2 r.rep = a • WithLp.toLp 2 p.rep + b₀ • WithLp.toLp 2 q.rep from
      PiLp.ext fun i ↦ (congr_fun hab i).symm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ b₀ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · have hS_eq : S = (ℝ ∙ WithLp.toLp 2 p.rep) ⊔ (ℝ ∙ WithLp.toLp 2 q.rep) := by
      dsimp [S]; rw [← Set.singleton_union, Submodule.span_union]
    rw [hS_eq] at hr
    obtain ⟨v₁, hv₁, v₂, hv₂, hvz⟩ := Submodule.mem_sup.mp hr
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨b₀, hb₀⟩ := Submodule.mem_span_singleton.mp hv₂
    have hvec : a • p.rep + b₀ • q.rep = r.rep := by
      ext i; simpa [← ha, ← hb₀] using congr_fun (congrArg WithLp.ofLp hvz) i
    rw [← hvec]; exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ b₀ (Submodule.mem_span_singleton_self _)))

/-- An injective self-map on `ℙ ℝ (Fin n → ℝ)` preserving orthogonality and projective lines. -/
structure IsOrthoCollineation {n : ℕ} (T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)) : Prop where
  /-- Injectivity of `T`. -/
  inj : Function.Injective T
  /-- Preservation of Euclidean orthogonality on representatives. -/
  ortho : ∀ p q, p.rep ⬝ᵥ q.rep = 0 → (T p).rep ⬝ᵥ (T q).rep = 0
  /-- Preservation of projective lines `joinLine`. -/
  line : ∀ p q r, r ∈ joinLine p q → T r ∈ joinLine (T p) (T q)

private lemma reflect_ortho {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {p q : ℙ ℝ (Fin n → ℝ)}
    (hTpq : (T p).rep ⬝ᵥ (T q).rep = 0) : p.rep ⬝ᵥ q.rep = 0 := by
  by_contra hne
  have hpq : p ≠ q := by rintro rfl; exact dotProduct_self_ne_zero (T p).rep_ne_zero hTpq
  let c : ℝ := (q.rep ⬝ᵥ p.rep) / (p.rep ⬝ᵥ p.rep); let w : Fin n → ℝ := q.rep - c • p.rep
  have hw0 : w ≠ 0 := fun hw ↦ hpq <| by
    symm; rw [← p.mk_rep, ← q.mk_rep, mk_eq_mk_iff_mem_span q.rep_ne_zero p.rep_ne_zero]
    exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hw).symm⟩
  have hwp : w ⬝ᵥ p.rep = 0 := by
    simp only [w, c, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (dotProduct_self_ne_zero p.rep_ne_zero), sub_self]
  let q' := Projectivization.mk ℝ w hw0
  have hq'p : q'.rep ⬝ᵥ p.rep = 0 :=
    dotProduct_eq_zero_of_mk_eq hw0 q'.rep_ne_zero q'.mk_rep.symm hwp
  have hq'_mem : q' ∈ joinLine p q := by
    rw [← Subspace.mem_submodule_iff _ hw0, submodule_joinLine,
      Projectivization.submodule_eq p, Projectivization.submodule_eq q]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
  have hTq'_mem : (T q').rep ∈ (ℝ ∙ (T p).rep) ⊔ (ℝ ∙ (T q).rep) := by
    have hm := (Subspace.mem_submodule_iff _ (T q').rep_ne_zero).mpr
      ((T q').mk_rep.symm ▸ hT.line p q q' hq'_mem)
    rwa [submodule_joinLine, Projectivization.submodule_eq (T p),
      Projectivization.submodule_eq (T q)] at hm
  obtain ⟨a, b, hv12⟩ := decomp_mem_sup_span hTq'_mem
  have ha0 : a = 0 := by
    have hdot : (a • (T p).rep + b • (T q).rep) ⬝ᵥ (T p).rep = 0 :=
      hv12.symm ▸ hT.ortho q' p hq'p
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (T q).rep (T p).rep,
      hTpq, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_eq_zero] at hdot
    exact hdot.resolve_right (dotProduct_self_ne_zero (T p).rep_ne_zero)
  rw [ha0, zero_smul, zero_add] at hv12
  have hq'_eq_q : q' = q := hT.inj <| by
    rw [← (T q').mk_rep, ← (T q).mk_rep, mk_eq_mk_iff_mem_span _ (T q).rep_ne_zero]
    exact Submodule.mem_span_singleton.mpr ⟨b, hv12⟩
  rw [hq'_eq_q, dotProduct_comm] at hq'p; exact hne hq'p

private lemma reflect_joinLine {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) (p q r : ℙ ℝ (Fin n → ℝ))
    (hTr : T r ∈ joinLine (T p) (T q)) : r ∈ joinLine p q := by
  by_cases hpq : p = q
  · subst hpq; rw [mem_joinLine_self_iff] at hTr ⊢; exact hT.inj hTr
  · obtain ⟨m, s, hps, hqs, hchar⟩ := exists_orthogonal_compl_fin_sub_two hpq
    rw [hchar]; intro i; apply reflect_ortho hT
    have hm := (Subspace.mem_submodule_iff _ (T r).rep_ne_zero).mpr ((T r).mk_rep.symm ▸ hTr)
    rw [submodule_joinLine, Projectivization.submodule_eq (T p),
      Projectivization.submodule_eq (T q)] at hm
    obtain ⟨a, b, hv12⟩ := decomp_mem_sup_span hm
    rw [← hv12, add_dotProduct, smul_dotProduct, smul_dotProduct,
      hT.ortho p (s i) (hps i), hT.ortho q (s i) (hqs i)]; simp

private lemma existsUnique_add_mem_submodule_of_mem_joinLine {n : ℕ}
    {p q r : ℙ ℝ (Fin n → ℝ)} (hr : r ∈ joinLine p q) (hrq : r ≠ q)
    {w : Fin n → ℝ} (hw : w ≠ 0) (hwp : Projectivization.mk ℝ w hw = p) :
    ∃! y : Fin n → ℝ, y ∈ q.submodule ∧ w + y ∈ r.submodule := by
  let z := q.rep; let u := r.rep
  have hz : z ≠ 0 := q.rep_ne_zero; have hu : u ≠ 0 := r.rep_ne_zero
  have hu_mem : u ∈ (ℝ ∙ w) ⊔ (ℝ ∙ z) := by
    have hr_sub := (Subspace.mem_submodule_iff _ hu).mpr (r.mk_rep.symm ▸ hr)
    rwa [submodule_joinLine, ← hwp, submodule_mk, Projectivization.submodule_eq q] at hr_sub
  obtain ⟨a, b, huv⟩ := decomp_mem_sup_span hu_mem
  have ha : a ≠ 0 := fun ha0 ↦ hrq <| (r.mk_rep).symm.trans <| by
    rw [ha0, zero_smul, zero_add] at huv; rw [← q.mk_rep, mk_eq_mk_iff_mem_span hu hz, ← huv]
    exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self z)
  have hyr : w + (a⁻¹ * b) • z ∈ r.submodule := by
    rw [show w + (a⁻¹ * b) • z = a⁻¹ • u by
      rw [← huv, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul],
      Projectivization.submodule_eq r]
    exact Submodule.smul_mem _ a⁻¹ (Submodule.mem_span_singleton_self u)
  have hyq : (a⁻¹ * b) • z ∈ q.submodule := by
    rw [Projectivization.submodule_eq q]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
  refine ⟨(a⁻¹ * b) • z, ⟨hyq, hyr⟩, fun y' ⟨hy'q, hy'r⟩ ↦ ?_⟩
  rw [Projectivization.submodule_eq r] at hyr hy'r
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hyr
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hy'r
  by_cases hc : c₁ = c₂
  · exact (add_left_cancel (hc₁.symm.trans (hc ▸ hc₂))).symm
  · have hsub : y' - (a⁻¹ * b) • z = (c₂ - c₁) • u := by
      rw [sub_smul, hc₂, hc₁, add_sub_add_left_eq_sub]
    have hu_q : u ∈ q.submodule := by
      rw [show u = (c₂ - c₁)⁻¹ • (y' - (a⁻¹ * b) • z) by
        rw [hsub, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hc))]]
      exact q.submodule.smul_mem _ (q.submodule.sub_mem hy'q hyq)
    exact absurd ((r.mk_rep).symm.trans (by
      rw [← q.mk_rep, mk_eq_mk_iff_mem_span hu hz, ← Projectivization.submodule_eq q]
      exact hu_q)) hrq

private lemma mk_smul_add_mem_joinLine {n : ℕ} {u v : Fin n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (a b : ℝ) (hab : a • u + b • v ≠ 0) :
    Projectivization.mk ℝ (a • u + b • v) hab ∈
      joinLine (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) := by
  rw [← Subspace.mem_submodule_iff _ hab, submodule_joinLine, submodule_mk, submodule_mk]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v)))

private lemma linearIndependent_fin3_eq_zero {n : ℕ} {x₀ x₁ x₂ : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![x₀, x₁, x₂]) {a b c : ℝ}
    (hsum : a • x₀ + b • x₁ + c • x₂ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![a, b, c] (by rw [Fin.sum_univ_three]; exact hsum)
  exact ⟨h 0, h 1, h 2⟩

/-- When `3 ≤ n`, any two vectors `x, y : Fin n → ℝ` fail to span `Fin n → ℝ`. -/
theorem exists_notMem_span_two {n : ℕ} (hn : 3 ≤ n) (x y : Fin n → ℝ) :
    ∃ z : Fin n → ℝ, z ∉ (ℝ ∙ x) ⊔ (ℝ ∙ y) := by
  by_contra! hall
  have h1 : Module.finrank ℝ (ℝ ∙ x) ≤ 1 := by
    by_cases hx : x = 0 <;> [subst hx; rw [finrank_span_singleton hx]]
    rw [Submodule.span_zero_singleton, finrank_bot]; norm_num
  have h2 : Module.finrank ℝ (ℝ ∙ y) ≤ 1 := by
    by_cases hy : y = 0 <;> [subst hy; rw [finrank_span_singleton hy]]
    rw [Submodule.span_zero_singleton, finrank_bot]; norm_num
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x) (ℝ ∙ y)
  have htop : (ℝ ∙ x) ⊔ (ℝ ∙ y) = ⊤ := eq_top_iff.mpr fun z _ ↦ hall z
  rw [htop, finrank_top, Module.finrank_fin_fun] at hsup; omega

private lemma linearIndependent_three_of_notMem {n : ℕ} {v u z : Fin n → ℝ}
    (hv : v ≠ 0) (hu : u ∉ ℝ ∙ v) (hz : z ∉ (ℝ ∙ v) ⊔ (ℝ ∙ u)) :
    LinearIndependent ℝ ![v, u, z] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc20
    have h1 : c 2 • z = -(c 0 • v + c 1 • u) := eq_neg_of_add_eq_zero_right hc
    have hzeq : z = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • u := by
      calc z = (c 2)⁻¹ • (c 2 • z) := (inv_smul_smul₀ hc20 z).symm
      _ = (c 2)⁻¹ • (-(c 0 • v + c 1 • u)) := by rw [h1]
      _ = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • u := by
        simp only [smul_neg, smul_add, smul_smul, neg_mul, neg_smul]; rw [neg_add_rev, add_comm]
    exact hz (hzeq ▸ Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))))
  rw [hc2, zero_smul, add_zero] at hc
  have h01 : c 0 = 0 ∧ c 1 = 0 := by
    by_cases hc10 : c 1 = 0
    · rw [hc10, zero_smul, add_zero, smul_eq_zero] at hc; exact ⟨hc.resolve_right hv, hc10⟩
    · exact absurd (Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, by
        have h1 : c 1 • u = -(c 0 • v) := eq_neg_of_add_eq_zero_right hc
        calc (-(c 1)⁻¹ * c 0) • v = (c 1)⁻¹ • (-(c 0 • v)) := by
              simp [smul_neg, neg_smul, smul_smul]
          _ = u := by rw [← h1, inv_smul_smul₀ hc10]⟩) hu
  intro i; fin_cases i <;> [exact h01.1; exact h01.2; exact hc2]

private lemma add_smul_ne_zero_of_notMem {n : ℕ} {v u : Fin n → ℝ} (hu : u ∉ ℝ ∙ v) (a : ℝ) :
    a • v + u ≠ 0 := fun h ↦ hu <| by
  rw [show u = (-a) • v by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

private lemma add_smul_notMem_of_notMem {n : ℕ} {v u : Fin n → ℝ} (hu : u ∉ ℝ ∙ v) (a : ℝ) :
    a • v + u ∉ ℝ ∙ v := fun h ↦ hu <| by
  rw [show u = (a • v + u) - a • v from (add_sub_cancel_left _ _).symm]
  exact Submodule.sub_mem _ h (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))

private lemma add_ne_zero_of_notMem {n : ℕ} {v u : Fin n → ℝ} (hu : u ∉ ℝ ∙ v) :
    v + u ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hu 1

private lemma add_notMem_of_notMem {n : ℕ} {v u : Fin n → ℝ} (hu : u ∉ ℝ ∙ v) :
    v + u ∉ ℝ ∙ v := by simpa only [one_smul] using add_smul_notMem_of_notMem hu 1

private lemma faureRealAux_hyp {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ}
    (hv : v ∉ ℝ ∙ e₀) :
    let hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
    let hev0 : e₀ + v ≠ 0 := add_ne_zero_of_notMem hv
    T (Projectivization.mk ℝ (e₀ + v) hev0) ∈
        joinLine (T (Projectivization.mk ℝ e₀ he₀)) (T (Projectivization.mk ℝ v hv0)) ∧
      T (Projectivization.mk ℝ (e₀ + v) hev0) ≠ T (Projectivization.mk ℝ v hv0) := by
  intro hv0 hev0
  refine ⟨hT.line _ _ _ (by
    simpa only [one_smul] using mk_smul_add_mem_joinLine he₀ hv0 1 1 (by simpa using hev0)),
    fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span hev0 hv0).mp (hT.inj h))
  have hc1 : c ≠ 1 := fun h1 ↦ he₀ (by
    rw [h1, one_smul] at hc; rw [← add_sub_cancel_right e₀ v, ← hc, sub_self])
  exact hv (Submodule.mem_span_singleton.mpr ⟨(c - 1)⁻¹, by
    have he0 : (c - 1) • v = e₀ := by rw [sub_smul, one_smul, hc]; abel
    rw [← he0, inv_smul_smul₀ (sub_ne_zero.mpr hc1)]⟩)

private noncomputable def faureRealAux {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) (v : Fin n → ℝ) : Fin n → ℝ := by
  classical exact if hv : v ∈ ℝ ∙ e₀ then 0 else
    let hyp := faureRealAux_hyp hT he₀ hv
    Classical.choose (existsUnique_add_mem_submodule_of_mem_joinLine hyp.1 hyp.2
      (T (Projectivization.mk ℝ e₀ he₀)).rep_ne_zero
      (T (Projectivization.mk ℝ e₀ he₀)).mk_rep).exists

private lemma faureRealAux_spec {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ}
    (hv : v ∉ ℝ ∙ e₀) (hv0 : v ≠ 0) (hev0 : e₀ + v ≠ 0) :
    faureRealAux hT he₀ v ∈ (T (Projectivization.mk ℝ v hv0)).submodule ∧
      (T (Projectivization.mk ℝ e₀ he₀)).rep + faureRealAux hT he₀ v ∈
        (T (Projectivization.mk ℝ (e₀ + v) hev0)).submodule := by
  classical let hyp := faureRealAux_hyp hT he₀ hv
  simpa only [faureRealAux, hv, ↓reduceDIte] using Classical.choose_spec
    (existsUnique_add_mem_submodule_of_mem_joinLine hyp.1 hyp.2
      (T (Projectivization.mk ℝ e₀ he₀)).rep_ne_zero
      (T (Projectivization.mk ℝ e₀ he₀)).mk_rep).exists

private lemma faureRealAux_ne_zero {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ}
    (hv : v ∉ ℝ ∙ e₀) : faureRealAux hT he₀ v ≠ 0 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _); have hev0 := add_ne_zero_of_notMem hv
  have hsp := (faureRealAux_spec hT he₀ hv hv0 hev0).2
  intro hz; rw [hz, add_zero] at hsp
  have heq : T (Projectivization.mk ℝ e₀ he₀) = T (Projectivization.mk ℝ (e₀ + v) hev0) := by
    rw [← (T (Projectivization.mk ℝ e₀ he₀)).mk_rep,
      ← (T (Projectivization.mk ℝ (e₀ + v) hev0)).mk_rep,
      mk_eq_mk_iff_mem_span (rep_ne_zero _) (rep_ne_zero _), ← Projectivization.submodule_eq]
    exact hsp
  have hmem := (mk_eq_mk_iff_mem_span hev0 he₀).mp (hT.inj heq).symm
  exact hv (by
    rw [show v = (e₀ + v) - e₀ from (add_sub_cancel_left e₀ v).symm]
    exact Submodule.sub_mem _ hmem (Submodule.mem_span_singleton_self e₀))

private lemma mk_faureRealAux {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ}
    (hv : v ∉ ℝ ∙ e₀) (hv0 : v ≠ 0) :
    Projectivization.mk ℝ (faureRealAux hT he₀ v) (faureRealAux_ne_zero hT he₀ hv) =
      T (Projectivization.mk ℝ v hv0) := by
  have hmem := (faureRealAux_spec hT he₀ hv hv0 (add_ne_zero_of_notMem hv)).1
  rw [← (T (Projectivization.mk ℝ v hv0)).mk_rep,
    mk_eq_mk_iff_mem_span _ (rep_ne_zero _), ← Projectivization.submodule_eq]; exact hmem

private lemma mk_add_faureRealAux {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ}
    (hv : v ∉ ℝ ∙ e₀) (hev0 : e₀ + v ≠ 0) :
    (T (Projectivization.mk ℝ e₀ he₀)).rep + faureRealAux hT he₀ v ≠ 0 ∧
      ∀ hne, Projectivization.mk ℝ
        ((T (Projectivization.mk ℝ e₀ he₀)).rep + faureRealAux hT he₀ v) hne =
        T (Projectivization.mk ℝ (e₀ + v) hev0) := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
  have hmem := (faureRealAux_spec hT he₀ hv hv0 hev0).2
  have hne : (T (Projectivization.mk ℝ e₀ he₀)).rep + faureRealAux hT he₀ v ≠ 0 := fun hz ↦ by
    have heq : T (Projectivization.mk ℝ v hv0) = T (Projectivization.mk ℝ e₀ he₀) := by
      rw [← mk_faureRealAux hT he₀ hv hv0, ← (T (Projectivization.mk ℝ e₀ he₀)).mk_rep,
        mk_eq_mk_iff_mem_span _ (rep_ne_zero _), eq_neg_of_add_eq_zero_right hz]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    exact hv ((mk_eq_mk_iff_mem_span hv0 he₀).mp (hT.inj heq))
  refine ⟨hne, fun hne' ↦ ?_⟩
  rw [← (T (Projectivization.mk ℝ (e₀ + v) hev0)).mk_rep,
    mk_eq_mk_iff_mem_span hne' (rep_ne_zero _), ← Projectivization.submodule_eq]; exact hmem

private lemma eq_faureRealAux {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ}
    (hv : v ∉ ℝ ∙ e₀) (hv0 : v ≠ 0) (hev0 : e₀ + v ≠ 0) {y : Fin n → ℝ}
    (hy1 : y ∈ (T (Projectivization.mk ℝ v hv0)).submodule)
    (hy2 : (T (Projectivization.mk ℝ e₀ he₀)).rep + y ∈
      (T (Projectivization.mk ℝ (e₀ + v) hev0)).submodule) :
    y = faureRealAux hT he₀ v := by
  have hyp := faureRealAux_hyp hT he₀ hv
  exact (existsUnique_add_mem_submodule_of_mem_joinLine hyp.1 hyp.2
    (T (Projectivization.mk ℝ e₀ he₀)).rep_ne_zero
    (T (Projectivization.mk ℝ e₀ he₀)).mk_rep).unique
    ⟨hy1, hy2⟩ (faureRealAux_spec hT he₀ hv hv0 hev0)

private lemma notMem_of_linearIndependent_fin3 {n : ℕ} {e₀ u v : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![e₀, u, v]) (a b c : ℝ) (hb : b ≠ 0 ∨ c ≠ 0) :
    a • e₀ + b • u + c • v ∉ ℝ ∙ e₀ := by
  intro h; obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
  have hz := linearIndependent_fin3_eq_zero hli
    (show (a - k) • e₀ + b • u + c • v = 0 by rw [sub_smul, hk]; abel)
  exact hb.elim (fun h ↦ h hz.2.1) (fun h ↦ h hz.2.2)

private lemma linearIndependent_faureRealAux_three {n : ℕ}
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ u v : Fin n → ℝ} (hli : LinearIndependent ℝ ![e₀, u, v])
    (he₀ : e₀ ≠ 0) :
    LinearIndependent ℝ
      ![(T (Projectivization.mk ℝ e₀ he₀)).rep,
        faureRealAux hT he₀ u, faureRealAux hT he₀ v] := by
  have hu0 : u ≠ 0 := hli.ne_zero 1; have hv0 : v ≠ 0 := hli.ne_zero 2
  have hu : u ∉ ℝ ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 0 (Or.inl one_ne_zero)
  have hv : v ∉ ℝ ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 0 1 (Or.inr one_ne_zero)
  have h01_ne : T (Projectivization.mk ℝ e₀ he₀) ≠ T (Projectivization.mk ℝ u hu0) := fun h ↦
    hu ((mk_eq_mk_iff_mem_span hu0 he₀).mp (hT.inj h).symm)
  have hv_not_join : T (Projectivization.mk ℝ v hv0) ∉
      joinLine (T (Projectivization.mk ℝ e₀ he₀)) (T (Projectivization.mk ℝ u hu0)) := by
    intro hmem
    have hsub := (Subspace.mem_submodule_iff _ hv0).mpr (reflect_joinLine hT _ _ _ hmem)
    rw [submodule_joinLine, submodule_mk, submodule_mk] at hsub
    obtain ⟨a, b, hv12⟩ := decomp_mem_sup_span hsub
    have hz := linearIndependent_fin3_eq_zero hli
      (show a • e₀ + b • u + (-1 : ℝ) • v = 0 by rw [neg_one_smul, hv12]; abel)
    norm_num at hz
  refine linearIndependent_three_of_notMem (rep_ne_zero _) (fun hmem ↦ ?_) (fun hmem ↦ ?_)
  · apply h01_ne; rw [← mk_faureRealAux hT he₀ hu hu0, ← (T (Projectivization.mk ℝ e₀ he₀)).mk_rep]
    exact ((mk_eq_mk_iff_mem_span (faureRealAux_ne_zero hT he₀ hu) (rep_ne_zero _)).mpr hmem).symm
  · apply hv_not_join
    rw [← mk_faureRealAux hT he₀ hv hv0,
      ← Subspace.mem_submodule_iff _ (faureRealAux_ne_zero hT he₀ hv),
      submodule_joinLine, ← (T (Projectivization.mk ℝ e₀ he₀)).mk_rep,
      ← mk_faureRealAux hT he₀ hu hu0, submodule_mk, submodule_mk]; exact hmem

private lemma mk_line_mem_sup_of_add {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {a b : ℝ} {x y z : Fin n → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (heq : a • x + b • y = z)
    {u v : Fin n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hux : Projectivization.mk ℝ u hu = T (Projectivization.mk ℝ x hx))
    (hvy : Projectivization.mk ℝ v hv = T (Projectivization.mk ℝ y hy)) :
    (T (Projectivization.mk ℝ z hz)).rep ∈ (ℝ ∙ u) ⊔ (ℝ ∙ v) := by
  have hab : a • x + b • y ≠ 0 := heq.symm ▸ hz
  have hmk : Projectivization.mk ℝ z hz = Projectivization.mk ℝ (a • x + b • y) hab :=
    (mk_eq_mk_iff_mem_span hz hab).mpr (Submodule.mem_span_singleton.mpr ⟨1, by rw [one_smul, heq]⟩)
  have hm := hT.line _ _ _ (hmk ▸ mk_smul_add_mem_joinLine hx hy a b hab)
  have hsub := (Subspace.mem_submodule_iff _ (T (Projectivization.mk ℝ z hz)).rep_ne_zero).mpr
    ((T (Projectivization.mk ℝ z hz)).mk_rep.symm ▸ hm)
  rwa [submodule_joinLine, ← hux, ← hvy, submodule_mk, submodule_mk] at hsub

private lemma faureRealAux_add_of_indep {n : ℕ}
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ u v : Fin n → ℝ} (hli : LinearIndependent ℝ ![e₀, u, v]) (he₀ : e₀ ≠ 0) :
    faureRealAux hT he₀ (u + v) =
      faureRealAux hT he₀ u + faureRealAux hT he₀ v := by
  have hu0 : u ≠ 0 := hli.ne_zero 1; have hv0 : v ≠ 0 := hli.ne_zero 2
  let f₀ := faureRealAux hT he₀; let w₀ := (T (Projectivization.mk ℝ e₀ he₀)).rep
  have hu : u ∉ ℝ ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 0 (Or.inl one_ne_zero)
  have hv : v ∉ ℝ ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 0 1 (Or.inr one_ne_zero)
  have huv : u + v ∉ ℝ ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 1 (Or.inl one_ne_zero)
  have huv0 : u + v ≠ 0 := fun h ↦ huv (h ▸ Submodule.zero_mem _)
  have heu0 := add_ne_zero_of_notMem hu; have hev0 := add_ne_zero_of_notMem hv
  have heuv0 := add_ne_zero_of_notMem huv
  have hWli := linearIndependent_faureRealAux_three hT hli he₀
  have hwf0u := mk_add_faureRealAux hT he₀ hu heu0; have hwf0v := mk_add_faureRealAux hT he₀ hv hev0
  have hf0u := mk_faureRealAux hT he₀ hu hu0; have hf0v := mk_faureRealAux hT he₀ hv hv0
  have hstep1 : w₀ + (f₀ u + f₀ v) ∈
      (T (Projectivization.mk ℝ (e₀ + (u + v)) heuv0)).submodule := by
    let z := (T (Projectivization.mk ℝ (e₀ + (u + v)) heuv0)).rep
    have hz := (T (Projectivization.mk ℝ (e₀ + (u + v)) heuv0)).rep_ne_zero
    have hz1 := mk_line_mem_sup_of_add hT heu0 hv0 heuv0 (by rw [one_smul, one_smul, add_assoc])
      hwf0u.1 (faureRealAux_ne_zero hT he₀ hv) (hwf0u.2 hwf0u.1) hf0v
    have hz2 := mk_line_mem_sup_of_add hT hev0 hu0 heuv0 (by rw [one_smul, one_smul]; abel)
      hwf0v.1 (faureRealAux_ne_zero hT he₀ hu) (hwf0v.2 hwf0v.1) hf0u
    obtain ⟨a₁, b₁, hz_eq1⟩ := decomp_mem_sup_span hz1
    obtain ⟨a₂, b₂, hz_eq2⟩ := decomp_mem_sup_span hz2
    obtain ⟨ha12, _, hb1a2⟩ := linearIndependent_fin3_eq_zero hWli (show
      (a₁ - a₂) • w₀ + (a₁ - b₂) • f₀ u + (b₁ - a₂) • f₀ v = 0 by
      calc (a₁ - a₂) • w₀ + (a₁ - b₂) • f₀ u + (b₁ - a₂) • f₀ v
        _ = (a₁ • (w₀ + f₀ u) + b₁ • f₀ v) - (a₂ • (w₀ + f₀ v) + b₂ • f₀ u) := by
            simp only [sub_smul, smul_add]; abel
        _ = 0 := by rw [hz_eq1, hz_eq2, sub_self])
    have ha1_eq_b1 : a₁ = b₁ := (sub_eq_zero.mp ha12).trans (sub_eq_zero.mp hb1a2).symm
    have ha1_ne : a₁ ≠ 0 := by
      rintro rfl; rw [← ha1_eq_b1, zero_smul, zero_smul, add_zero] at hz_eq1; exact hz hz_eq1.symm
    rw [show w₀ + (f₀ u + f₀ v) = a₁⁻¹ • z by
      dsimp only [z, w₀, f₀]
      rw [← hz_eq1, ← ha1_eq_b1, ← smul_add, ← add_assoc, inv_smul_smul₀ ha1_ne],
      Projectivization.submodule_eq]
    exact Submodule.smul_mem _ a₁⁻¹ (Submodule.mem_span_singleton_self z)
  have hstep2 : f₀ u + f₀ v ∈ (T (Projectivization.mk ℝ (u + v) huv0)).submodule := by
    let y := (T (Projectivization.mk ℝ (u + v) huv0)).rep
    have hy := (T (Projectivization.mk ℝ (u + v) huv0)).rep_ne_zero
    have hy1 := mk_line_mem_sup_of_add hT hu0 hv0 huv0 (by rw [one_smul, one_smul])
      (faureRealAux_ne_zero hT he₀ hu) (faureRealAux_ne_zero hT he₀ hv) hf0u hf0v
    have hy2 : y ∈ (ℝ ∙ w₀) ⊔ (ℝ ∙ (w₀ + (f₀ u + f₀ v))) := by
      have hw0uv : w₀ + (f₀ u + f₀ v) ≠ 0 := fun h0 ↦ one_ne_zero
        (linearIndependent_fin3_eq_zero hWli (by
          rw [one_smul, one_smul, one_smul, add_assoc]; exact h0)).1
      have hmk_euv : Projectivization.mk ℝ (w₀ + (f₀ u + f₀ v)) hw0uv =
          T (Projectivization.mk ℝ (e₀ + (u + v)) heuv0) :=
        ((mk_eq_mk_iff_mem_span hw0uv (rep_ne_zero _)).mpr
          (by rw [← Projectivization.submodule_eq]; exact hstep1)).trans
          (T (Projectivization.mk ℝ (e₀ + (u + v)) heuv0)).mk_rep
      exact mk_line_mem_sup_of_add hT he₀ heuv0 huv0 (by rw [neg_one_smul, one_smul]; abel)
        (rep_ne_zero _) hw0uv (T (Projectivization.mk ℝ e₀ he₀)).mk_rep hmk_euv
    obtain ⟨d₁, d₂, hy_eq1⟩ := decomp_mem_sup_span hy1
    obtain ⟨c₁, c₂, hy_eq2⟩ := decomp_mem_sup_span hy2
    obtain ⟨_, hc2d1, hc2d2⟩ := linearIndependent_fin3_eq_zero hWli (show
      (c₁ + c₂) • w₀ + (c₂ - d₁) • f₀ u + (c₂ - d₂) • f₀ v = 0 by
      calc (c₁ + c₂) • w₀ + (c₂ - d₁) • f₀ u + (c₂ - d₂) • f₀ v
        _ = (c₁ • w₀ + c₂ • (w₀ + (f₀ u + f₀ v))) - (d₁ • f₀ u + d₂ • f₀ v) := by
            simp only [add_smul, sub_smul, smul_add]; abel
        _ = 0 := sub_eq_zero.mpr (hy_eq2.trans hy_eq1.symm))
    have hd1 := (sub_eq_zero.mp hc2d1).symm; have hd2 := (sub_eq_zero.mp hc2d2).symm
    have hc2_ne : c₂ ≠ 0 := by
      rintro rfl; rw [hd1, hd2, zero_smul, zero_smul, add_zero] at hy_eq1; exact hy hy_eq1.symm
    rw [show f₀ u + f₀ v = c₂⁻¹ • y by
      dsimp only [y, f₀]
      rw [← hy_eq1, hd1, hd2, ← smul_add, inv_smul_smul₀ hc2_ne], Projectivization.submodule_eq]
    exact Submodule.smul_mem _ c₂⁻¹ (Submodule.mem_span_singleton_self y)
  exact (eq_faureRealAux hT he₀ huv huv0 heuv0 hstep2 hstep1).symm

private lemma faureRealAux_neg {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {z : Fin n → ℝ} (hz : z ∉ ℝ ∙ e₀) :
    faureRealAux hT he₀ (-z) = -faureRealAux hT he₀ z := by
  obtain ⟨x, hx⟩ := exists_notMem_span_two hn e₀ z
  have hli1 : LinearIndependent ℝ ![e₀, x, z] := by
    refine linearIndependent_three_of_notMem he₀ (fun h ↦ hx (Submodule.mem_sup_left h))
      fun hmem ↦ ?_
    obtain ⟨v₁, hv₁, v₂, hv₂, hxv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hc : c ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hxv; exact hz (hxv ▸ hv₁)
    have hxz : x = (-c⁻¹) • v₁ + c⁻¹ • z := by
      calc x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc x).symm
      _ = c⁻¹ • (z - v₁) := by rw [← hxv, add_sub_cancel_left]
      _ = (-c⁻¹) • v₁ + c⁻¹ • z := by rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    exact hx (hxz ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hv₁))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))))
  have hli2 : LinearIndependent ℝ ![e₀, x + z, -z] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    obtain ⟨h0, h1, h12⟩ := linearIndependent_fin3_eq_zero hli1 (by
      calc c 0 • e₀ + c 1 • x + (c 1 - c 2) • z
        _ = c 0 • e₀ + c 1 • (x + z) + c 2 • (-z) := by
            simp only [smul_add, sub_smul, smul_neg]; abel
        _ = 0 := hc)
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact neg_eq_zero.mp (by rwa [h1, zero_sub] at h12)
  have hadd1 := faureRealAux_add_of_indep hT hli1 he₀
  have hadd2 := faureRealAux_add_of_indep hT hli2 he₀
  rw [add_neg_cancel_right, hadd1] at hadd2
  exact eq_neg_of_add_eq_zero_right (add_left_cancel (by
    simpa only [add_zero, add_assoc] using hadd2.symm))

private lemma faureRealAux_add_of_notMem {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {u v : Fin n → ℝ}
    (hu : u ∉ ℝ ∙ e₀) (hv : v ∉ ℝ ∙ e₀) (huv : u + v ∉ ℝ ∙ e₀) :
    faureRealAux hT he₀ (u + v) = faureRealAux hT he₀ u + faureRealAux hT he₀ v := by
  by_cases hvu : v ∈ (ℝ ∙ e₀) ⊔ (ℝ ∙ u)
  · obtain ⟨z, hz⟩ := exists_notMem_span_two hn e₀ u
    have hli1 := linearIndependent_three_of_notMem he₀ hu hz
    have hli2 : LinearIndependent ℝ ![e₀, v, -z] :=
      linearIndependent_three_of_notMem he₀ hv fun hmem ↦ hz <|
        (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvu)))
          (by simpa only [neg_neg] using Submodule.neg_mem _ hmem)
    have hli3 : LinearIndependent ℝ ![e₀, u + z, v - z] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
      have hc12 : c 1 = c 2 := by
        by_contra hne
        have hz_mem : (c 1 - c 2) • z = -(c 0 • e₀ + c 1 • u + c 2 • v) := by
          change c 0 • e₀ + c 1 • (u + z) + c 2 • (v - z) = 0 at hc
          calc (c 1 - c 2) • z
            _ = c 0 • e₀ + c 1 • (u + z) + c 2 • (v - z) -
                  (c 0 • e₀ + c 1 • u + c 2 • v) := by
                simp only [sub_smul, smul_add, smul_sub]; abel
            _ = -(c 0 • e₀ + c 1 • u + c 2 • v) := by rw [hc, zero_sub]
        refine hz (by
          rw [show z = (c 1 - c 2)⁻¹ • (-(c 0 • e₀ + c 1 • u + c 2 • v)) by
            rw [← hz_mem, inv_smul_smul₀ (sub_ne_zero.mpr hne)]]
          exact Submodule.smul_mem _ _ <| Submodule.neg_mem _ <| Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
                (Submodule.mem_span_singleton_self e₀)))
              (Submodule.mem_sup_right (Submodule.smul_mem _ _
                (Submodule.mem_span_singleton_self u)))) ((ℝ ∙ e₀ ⊔ ℝ ∙ u).smul_mem _ hvu))
      rw [hc12] at hc
      have h02 : c 0 = 0 ∧ c 2 = 0 := by
        have hsum : c 0 • e₀ + c 2 • (u + v) = 0 := by
          calc c 0 • e₀ + c 2 • (u + v)
            _ = c 0 • e₀ + c 2 • (u + z) + c 2 • (v - z) := by simp only [smul_add, smul_sub]; abel
            _ = 0 := hc
        by_cases hc20 : c 2 = 0
        · rw [hc20, zero_smul, add_zero, smul_eq_zero] at hsum; exact ⟨hsum.resolve_right he₀, hc20⟩
        · exact absurd (Submodule.mem_span_singleton.mpr ⟨-(c 2)⁻¹ * c 0, by
            have h1 : c 2 • (u + v) = -(c 0 • e₀) := eq_neg_of_add_eq_zero_right hsum
            calc (-(c 2)⁻¹ * c 0) • e₀ = (c 2)⁻¹ • (-(c 0 • e₀)) := by
                  simp [smul_neg, neg_smul, smul_smul]
              _ = u + v := by rw [← h1, inv_smul_smul₀ hc20]⟩) huv
      intro i; fin_cases i <;> [exact h02.1; exact hc12.trans h02.2; exact h02.2]
    have hadd1 := faureRealAux_add_of_indep hT hli1 he₀
    have hadd2 : faureRealAux hT he₀ (v + -z) =
        faureRealAux hT he₀ v + faureRealAux hT he₀ (-z) :=
      faureRealAux_add_of_indep hT hli2 he₀
    have hadd3 : faureRealAux hT he₀ ((u + z) + (v - z)) =
        faureRealAux hT he₀ (u + z) + faureRealAux hT he₀ (v - z) :=
      faureRealAux_add_of_indep hT hli3 he₀
    have hneg := faureRealAux_neg hn hT he₀ (fun h ↦ hz (Submodule.mem_sup_left h))
    rw [show (u + z) + (v - z) = u + v by abel, sub_eq_add_neg v z, hadd1, hadd2, hneg] at hadd3
    rw [hadd3]; abel
  · exact faureRealAux_add_of_indep hT (linearIndependent_three_of_notMem he₀ hu hvu) he₀

private lemma faureRealAux_add_e₀ {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {v : Fin n → ℝ} (hv : v ∉ ℝ ∙ e₀) :
    faureRealAux hT he₀ (e₀ + v) - faureRealAux hT he₀ v =
      (T (Projectivization.mk ℝ e₀ he₀)).rep := by
  let f₀ := faureRealAux hT he₀; let w₀ := (T (Projectivization.mk ℝ e₀ he₀)).rep
  obtain ⟨z, hz⟩ := exists_notMem_span_two hn e₀ v
  have hz_not : z ∉ ℝ ∙ e₀ := fun h ↦ hz (Submodule.mem_sup_left h)
  have hev_not := add_notMem_of_notMem hv; have hez_not := add_notMem_of_notMem hz_not
  have hevz_not : (e₀ + v) + z ∉ ℝ ∙ e₀ := fun h ↦ hz <| by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    rw [show z = (c - 1) • e₀ + (-1 : ℝ) • v by rw [sub_smul, one_smul, neg_one_smul, hc]; abel]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  have hsub_eq : f₀ (e₀ + v) - f₀ v = f₀ (e₀ + z) - f₀ z := by
    have h1 := faureRealAux_add_of_notMem hn hT he₀ hev_not hz_not hevz_not
    have h2 := faureRealAux_add_of_notMem hn hT he₀ hez_not hv
      (by simpa only [add_right_comm] using hevz_not)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1, ← h2, add_right_comm])
  have hWli :=
    linearIndependent_faureRealAux_three hT (linearIndependent_three_of_notMem he₀ hv hz) he₀
  have hev0 := add_ne_zero_of_notMem hv; have hez0 := add_ne_zero_of_notMem hz_not
  have heev0 := add_ne_zero_of_notMem hev_not; have heez0 := add_ne_zero_of_notMem hez_not
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp <| by
    have hf0 := (faureRealAux_spec hT he₀ hev_not hev0 heev0).1
    have hwf := mk_add_faureRealAux hT he₀ hv hev0; rwa [← hwf.2 hwf.1, submodule_mk] at hf0
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp <| by
    have hf0 := (faureRealAux_spec hT he₀ hez_not hez0 heez0).1
    have hwf := mk_add_faureRealAux hT he₀ hz_not hez0; rwa [← hwf.2 hwf.1, submodule_mk] at hf0
  have hdiff : (s - t) • w₀ + (s - 1) • f₀ v + (-(t - 1)) • f₀ z = 0 := by
    calc (s - t) • w₀ + (s - 1) • f₀ v + (-(t - 1)) • f₀ z
      _ = (s • (w₀ + f₀ v) - f₀ v) - (t • (w₀ + f₀ z) - f₀ z) := by
          simp only [sub_smul, smul_add, neg_smul, one_smul]; abel
      _ = 0 := by rw [hs, ht, sub_eq_zero.mpr hsub_eq]
  have hs_eq : s = 1 := sub_eq_zero.mp (linearIndependent_fin3_eq_zero hWli hdiff).2.1
  rw [← hs, hs_eq, one_smul, add_sub_cancel_right]

private lemma faureRealAux_add_smul_e₀_sub_eq {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) (a : ℝ) {u v : Fin n → ℝ}
    (hu : u ∉ ℝ ∙ e₀) (hv : v ∉ ℝ ∙ e₀) :
    faureRealAux hT he₀ (a • e₀ + u) - faureRealAux hT he₀ u =
      faureRealAux hT he₀ (a • e₀ + v) - faureRealAux hT he₀ v := by
  let f₀ := faureRealAux hT he₀
  have hstep : ∀ x y : Fin n → ℝ, x ∉ ℝ ∙ e₀ → y ∉ ℝ ∙ e₀ → x + y ∉ ℝ ∙ e₀ →
      f₀ (a • e₀ + x) - f₀ x = f₀ (a • e₀ + y) - f₀ y := fun x y hx hy hxy ↦ by
    have haxy := add_smul_notMem_of_notMem hxy a
    have h1 := faureRealAux_add_of_notMem hn hT he₀
      (add_smul_notMem_of_notMem hx a) hy (by simpa only [add_assoc] using haxy)
    have h2 := faureRealAux_add_of_notMem hn hT he₀
      (add_smul_notMem_of_notMem hy a) hx (by simpa only [add_assoc, add_comm y x] using haxy)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1, ← h2, add_assoc, add_assoc, add_comm y x])
  by_cases huv : u + v ∉ ℝ ∙ e₀
  · exact hstep u v hu hv huv
  · push Not at huv; obtain ⟨z, hz⟩ := exists_notMem_span_two hn e₀ u
    have hz_not : z ∉ ℝ ∙ e₀ := fun h ↦ hz (Submodule.mem_sup_left h)
    have huz_not : u + z ∉ ℝ ∙ e₀ := fun h ↦ hz <| by
      rw [show z = (u + z) - u from (add_sub_cancel_left u z).symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    have hzv_not : z + v ∉ ℝ ∙ e₀ := fun h ↦ hz <| by
      rw [show z = ((z + v) - (u + v)) + u by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ h huv))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    exact (hstep u z hu hz_not huz_not).trans (hstep z v hz_not hv hzv_not)

/-- Additive representative lift of an `IsOrthoCollineation` `T`, normalized using base vectors
`e₀` and `e₁ ∉ ℝ ∙ e₀`. -/
noncomputable def faureRealMap {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) (e₁ : Fin n → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := by
  classical exact if hx : x ∈ ℝ ∙ e₀ then
    faureRealAux hT he₀ ((Classical.choose (Submodule.mem_span_singleton.mp hx)) • e₀ + e₁) -
      faureRealAux hT he₀ e₁
  else faureRealAux hT he₀ x

private lemma faureRealMap_of_notMem {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) (e₁ : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∉ ℝ ∙ e₀) : faureRealMap hT he₀ e₁ x = faureRealAux hT he₀ x := by
  classical simp only [faureRealMap, hx, ↓reduceDIte]

private lemma faureRealMap_smul_e₀ {n : ℕ} {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)}
    (hT : IsOrthoCollineation T) {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) (e₁ : Fin n → ℝ) (a : ℝ) :
    faureRealMap hT he₀ e₁ (a • e₀) =
      faureRealAux hT he₀ (a • e₀ + e₁) - faureRealAux hT he₀ e₁ := by
  classical
  have hx : a • e₀ ∈ ℝ ∙ e₀ := Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀)
  have ha := smul_left_injective ℝ he₀ (Classical.choose_spec (Submodule.mem_span_singleton.mp hx))
  simp only [faureRealMap, dite_eq_left hx, ha]

/-- `faureRealMap` evaluates to `(T [e₀]).rep` at `e₀`. -/
theorem faureRealMap_e₀ {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀) :
    faureRealMap hT he₀ e₁ e₀ = (T (Projectivization.mk ℝ e₀ he₀)).rep := by
  have h1 := faureRealMap_smul_e₀ hT he₀ e₁ 1; rw [one_smul] at h1
  exact h1.trans (faureRealAux_add_e₀ hn hT he₀ he₁)

private lemma faureRealMap_add_smul_e₀_notMem {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀)
    (a : ℝ) {v : Fin n → ℝ} (hv : v ∉ ℝ ∙ e₀) :
    faureRealMap hT he₀ e₁ (a • e₀ + v) =
      faureRealMap hT he₀ e₁ (a • e₀) + faureRealMap hT he₀ e₁ v := by
  rw [faureRealMap_of_notMem hT he₀ e₁ (add_smul_notMem_of_notMem hv a),
    faureRealMap_of_notMem hT he₀ e₁ hv, faureRealMap_smul_e₀,
    faureRealAux_add_smul_e₀_sub_eq hn hT he₀ a he₁ hv]; abel

/-- Additivity of `faureRealMap` on `Fin n → ℝ` (`3 ≤ n`). -/
theorem faureRealMap_add {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀) (x y : Fin n → ℝ) :
    faureRealMap hT he₀ e₁ (x + y) = faureRealMap hT he₀ e₁ x + faureRealMap hT he₀ e₁ y := by
  by_cases hx : x ∈ ℝ ∙ e₀ <;> by_cases hy : y ∈ ℝ ∙ e₀
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← add_smul, faureRealMap_smul_e₀, faureRealMap_smul_e₀, faureRealMap_smul_e₀]
    have hbe1 := add_smul_notMem_of_notMem he₁ b
    have h1 := faureRealMap_add_smul_e₀_notMem hn hT he₀ he₁ a hbe1
    rw [faureRealMap_of_notMem hT he₀ e₁ (add_smul_notMem_of_notMem hbe1 a),
      faureRealMap_of_notMem hT he₀ e₁ hbe1, faureRealMap_smul_e₀] at h1
    rw [show (a + b) • e₀ + e₁ = a • e₀ + (b • e₀ + e₁) by rw [add_smul, add_assoc], h1]; abel
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact faureRealMap_add_smul_e₀_notMem hn hT he₀ he₁ a hy
  · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [add_comm, faureRealMap_add_smul_e₀_notMem hn hT he₀ he₁ b hx, add_comm]
  · by_cases hxy : x + y ∈ ℝ ∙ e₀
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxy
      have hnegx : -x ∉ ℝ ∙ e₀ := fun h ↦ hx (by simpa using Submodule.neg_mem _ h)
      have h1 := faureRealMap_add_smul_e₀_notMem hn hT he₀ he₁ a hnegx
      rw [show a • e₀ + -x = y by rw [ha]; abel, ha, faureRealMap_of_notMem hT he₀ e₁ hnegx,
        faureRealAux_neg hn hT he₀ hx, ← faureRealMap_of_notMem hT he₀ e₁ hx] at h1
      calc faureRealMap hT he₀ e₁ (x + y)
        _ = faureRealMap hT he₀ e₁ (x + y) +
              -faureRealMap hT he₀ e₁ x + faureRealMap hT he₀ e₁ x := by abel
        _ = faureRealMap hT he₀ e₁ x + faureRealMap hT he₀ e₁ y := by rw [← h1, add_comm]
    · rw [faureRealMap_of_notMem hT he₀ e₁ hxy, faureRealMap_of_notMem hT he₀ e₁ hx,
        faureRealMap_of_notMem hT he₀ e₁ hy]
      exact faureRealAux_add_of_notMem hn hT he₀ hx hy hxy

/-- `faureRealMap` maps `0` to `0`. -/
theorem faureRealMap_zero {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀) :
    faureRealMap hT he₀ e₁ 0 = 0 := by
  have h0 := faureRealMap_add hn hT he₀ he₁ 0 0; rw [add_zero] at h0
  exact add_right_cancel (by simpa only [zero_add] using h0.symm)

/-- For nonzero `v`, `faureRealMap` returns a nonzero vector representing `T [v]`. -/
theorem faureRealMap_ne_zero_and_mk {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    faureRealMap hT he₀ e₁ v ≠ 0 ∧
      ∀ hfv, Projectivization.mk ℝ (faureRealMap hT he₀ e₁ v) hfv =
        T (Projectivization.mk ℝ v hv) := by
  by_cases hv_mem : v ∈ ℝ ∙ e₀
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
    have ha : a ≠ 0 := fun ha0 ↦ hv (by rw [ha0, zero_smul])
    let f₀ := faureRealAux hT he₀; let w₀ := (T (Projectivization.mk ℝ e₀ he₀)).rep
    obtain ⟨e₂, he₂⟩ := exists_notMem_span_two hn e₀ e₁
    have hWli := linearIndependent_faureRealAux_three hT
      (linearIndependent_three_of_notMem he₀ he₁ he₂) he₀
    have hfe_mem : ∀ {z : Fin n → ℝ} (hz : z ∉ ℝ ∙ e₀),
        faureRealMap hT he₀ e₁ (a • e₀) ∈ (ℝ ∙ w₀) ⊔ (ℝ ∙ f₀ z) := fun {z} hz ↦ by
      have haz_not := add_smul_notMem_of_notMem hz a; have haz0 := add_smul_ne_zero_of_notMem hz a
      have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ Submodule.zero_mem _)
      have hcol := hT.line _ _ _ (by
        simpa only [one_smul] using mk_smul_add_mem_joinLine he₀ hz0 a 1 (by simpa using haz0))
      have hsub_mem := (Subspace.mem_submodule_iff _ (faureRealAux_ne_zero hT he₀ haz_not)).mpr <|
        by rw [mk_faureRealAux hT he₀ haz_not haz0]; exact hcol
      have hfz_sub : f₀ (a • e₀ + z) ∈ (ℝ ∙ w₀) ⊔ (ℝ ∙ f₀ z) := by
        rwa [submodule_joinLine, ← (T (Projectivization.mk ℝ e₀ he₀)).mk_rep,
          ← mk_faureRealAux hT he₀ hz hz0, submodule_mk, submodule_mk] at hsub_mem
      rw [faureRealMap_smul_e₀, faureRealAux_add_smul_e₀_sub_eq hn hT he₀ a he₁ hz]
      exact Submodule.sub_mem _ hfz_sub
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain ⟨c₁, d₁, h1eq⟩ := decomp_mem_sup_span (hfe_mem he₁)
    obtain ⟨c₂, d₂, h2eq⟩ := decomp_mem_sup_span (hfe_mem (fun h ↦ he₂ (Submodule.mem_sup_left h)))
    have hd1 := (linearIndependent_fin3_eq_zero hWli (show
      (c₁ - c₂) • w₀ + d₁ • f₀ e₁ + (-d₂) • f₀ e₂ = 0 by
      calc (c₁ - c₂) • w₀ + d₁ • f₀ e₁ + (-d₂) • f₀ e₂
        _ = (c₁ • w₀ + d₁ • f₀ e₁) - (c₂ • w₀ + d₂ • f₀ e₂) := by
            simp only [sub_smul, neg_smul]; abel
        _ = 0 := sub_eq_zero.mpr (h1eq.trans h2eq.symm))).2.1
    have hfa_eq : faureRealMap hT he₀ e₁ (a • e₀) = c₁ • w₀ := by
      rw [← h1eq, hd1, zero_smul, add_zero]
    have hc1 : c₁ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hfa_eq
      have heq_f : f₀ (a • e₀ + e₁) = f₀ e₁ :=
        sub_eq_zero.mp (by simpa only [faureRealMap_smul_e₀] using hfa_eq)
      have hae10 := add_smul_ne_zero_of_notMem he₁ a
      have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
      have hmk_eq : T (Projectivization.mk ℝ (a • e₀ + e₁) hae10) =
          T (Projectivization.mk ℝ e₁ he10) := by
        rw [← mk_faureRealAux hT he₀ (add_smul_notMem_of_notMem he₁ a) hae10,
          ← mk_faureRealAux hT he₀ he₁ he10]; simp only [f₀, heq_f]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        ((mk_eq_mk_iff_mem_span hae10 he10).mp (hT.inj hmk_eq))
      have hr1 : r ≠ 1 := fun h1 ↦ hv (by
        rw [h1, one_smul] at hr; rw [← add_sub_cancel_right (a • e₀) e₁, ← hr, sub_self])
      exact he₁ (Submodule.mem_span_singleton.mpr ⟨(r - 1)⁻¹ * a, by
        have h1 : (r - 1) • e₁ = a • e₀ := by rw [sub_smul, one_smul, hr, add_sub_cancel_right]
        calc ((r - 1)⁻¹ * a) • e₀ = (r - 1)⁻¹ • ((r - 1) • e₁) := by rw [mul_smul, h1]
          _ = e₁ := inv_smul_smul₀ (sub_ne_zero.mpr hr1) e₁⟩)
    refine ⟨by rw [hfa_eq]; exact smul_ne_zero hc1 (rep_ne_zero _), fun hfv ↦ ?_⟩
    rw [show Projectivization.mk ℝ (faureRealMap hT he₀ e₁ (a • e₀)) hfv =
        Projectivization.mk ℝ w₀ (rep_ne_zero _) by
      rw [mk_eq_mk_iff_mem_span hfv (rep_ne_zero _), hfa_eq]
      exact Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self _),
      show Projectivization.mk ℝ (a • e₀) hv = Projectivization.mk ℝ e₀ he₀ by
        rw [mk_eq_mk_iff_mem_span hv he₀]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀),
      (T (Projectivization.mk ℝ e₀ he₀)).mk_rep]
  · refine ⟨by rw [faureRealMap_of_notMem hT he₀ e₁ hv_mem]
               exact faureRealAux_ne_zero hT he₀ hv_mem, fun hfv ↦ ?_⟩
    simp only [faureRealMap_of_notMem hT he₀ e₁ hv_mem]; exact mk_faureRealAux hT he₀ hv_mem hv

end CollineationLift

end Papers.arxiv_2606_20126
