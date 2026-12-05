/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Raphael Steiner, Stéphan
   Thomassé, Yuval Wigderson, "Asymmetric Homomorphism Thresholds for Graphs of Large Odd
   Girth", arXiv:2609.25390v1, https://arxiv.org/abs/2609.25390v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25390.Defs
public import Papers.arxiv_2609_25390.GeneralizedMycielskian

import PaperLib.Geometry.Sphere.VoronoiComparison
import PaperLib.Topology.BorsukUlam.KuhnParity
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Borsuk Graphs, Template Construction, and Asymmetric Homomorphism Threshold Lower Bounds

This module formalizes Sections 2.2, 2.3, and 2.4 of Bourneuf, Steiner, Thomassé, and Wigderson
(*Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth*, `arXiv:2609.25390`):

1. **Chromatic lower bound for Borsuk graphs (`not_colorable_borsukGraph`)**: for every
   $d \in \mathbb{N}$ and $\theta > 0$, the infinite Borsuk graph $Bor(d, \theta)$ is not
   $(d + 1)$-colorable, deduced from `AntipodalSphere.borsukUlamFor`.
2. **de Bruijn–Erdős finite subgraph extraction (`colorable_of_forall_finset_induce`,
   `exists_finset_not_colorable_borsukGraph`)**: compactness of graph colorings via Tychonoff's
   theorem yields a finite induced subgraph $Bor(d, \iota)[X]$ with $\chi(Bor(d, \iota)[X]) > C$
   whenever $C \le d + 1$.
3. **Regular spherical cap cover (`exists_indepSet_cover_borsukGraph`)**: for every
   $d \in \mathbb{N}$ and $\eta > 0$, there exists $\theta \in (0, \pi)$ such that every finite
   subset $X \subseteq S^d$ admits a finite regular cover by independent sets of
   $Bor(d, \theta)[X]$ in which each vertex of $X$ lies in at least a $1 / (2 + \eta)$ fraction
   of the cover sets.
4. **High-odd-girth template blow-up (`exists_highOddGirth_noHom_graph`)**: given $N \ge 1$,
   $\varepsilon > 0$, and a nonbipartite finite graph $H$, constructs a finite graph $H'$ with
   $\mathrm{og}(H') \ge \mathrm{og}(H) + 4$, minimum degree at least
   $(1 / (3|V(H)|) - \varepsilon)|V(H')|$, and no homomorphisms to graphs of order at most $N$
   unless $H$ already admits one.
5. **Asymmetric homomorphism threshold lower bound (`le_asymHomThreshold_iteratedGenMycielski`)**:
   for all $k \ge 2$ and $t \ge 3$,
   $\delta_{\hom}(\{C_3, \dots, C_{2k+1}\}, \{C_3, \dots, C_{2k-3}, \Gamma_{k-2}^t\}) \ge
   1 / (3|V(\Gamma_{k-2}^t)|)$.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Chromatic Number of Borsuk Graphs via Borsuk–Ulam -/

private def toSpherePt {d : ℕ} (u : AntipodalSphere (d + 1)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨u.1, u.2⟩

private lemma antipodalSphere_ne_zero {d : ℕ} (u : AntipodalSphere (d + 1)) : u.1 ≠ 0 := by
  intro h0; have h1 := AntipodalSphere.norm_val u; simp [h0] at h1

private lemma sphereAngularDist_eq_sphericalDist {d : ℕ} (u v : AntipodalSphere (d + 1)) :
    sphereAngularDist u v = Metric.sphericalDist (toSpherePt u) (toSpherePt v) :=
  (Metric.sphericalDist_eq_angle (toSpherePt u) (toSpherePt v)).symm

private lemma toSpherePt_antipodal {d : ℕ} (u : AntipodalSphere (d + 1)) :
    toSpherePt ((Multiplicative.ofAdd (1 : ZMod 2)) • u) = -toSpherePt u := by
  apply Subtype.ext; change ((Multiplicative.ofAdd (1 : ZMod 2)) • u).1 = -u.1
  rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide), neg_one_smul]

private lemma sphereAngularDist_self_neg {d : ℕ} (x : AntipodalSphere (d + 1)) :
    sphereAngularDist x ((Multiplicative.ofAdd (1 : ZMod 2)) • x) = Real.pi := by
  have hsmul : ((Multiplicative.ofAdd (1 : ZMod 2)) • x).1 = -x.1 := by
    rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide), neg_one_smul]
  rw [sphereAngularDist_def, hsmul,
    InnerProductGeometry.angle_self_neg_of_ne_zero (antipodalSphere_ne_zero x)]

private lemma exists_near_mem_of_infDist_zero {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hSne : S.Nonempty)
    {x : AntipodalSphere (d + 1)} (hinf : Metric.infDist x.1 S = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ S, ∀ u : AntipodalSphere (d + 1), u.1 = y → sphereAngularDist x u < δ := by
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
    fun p ↦ Metric.sphericalDist (toSpherePt x) p
  have hf_cont : Continuous f :=
    Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id)
  have hf0 : f (toSpherePt x) = 0 := Metric.sphericalDist_self (toSpherePt x)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt δ hδ
  obtain ⟨y, hyS, hydist⟩ := (Metric.infDist_lt_iff hSne).mp (hinf ▸ hr)
  refine ⟨y, hyS, fun u huy ↦ ?_⟩
  have hux : dist (toSpherePt u) (toSpherePt x) < r := by
    rw [Subtype.dist_eq]; change dist u.1 x.1 < r; rw [huy, _root_.dist_comm]; exact hydist
  have hdist_lt := hball hux
  rw [hf0, Real.dist_eq, sub_zero] at hdist_lt
  rw [sphereAngularDist_eq_sphericalDist]
  exact (abs_lt.mp hdist_lt).2

/-- For every dimension `d : ℕ` and threshold `θ > 0`, the Borsuk graph `borsukGraph d θ` is not
`(d + 1)`-colorable (i.e., $\chi(Bor(d, \theta)) \ge d + 2$). -/
theorem not_colorable_borsukGraph (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ¬ (borsukGraph d θ).Colorable (d + 1) := by
  rintro ⟨c⟩; set θ' : ℝ := min θ (Real.pi / 2)
  have hθ'_pos : 0 < θ' := lt_min hθ Real.pi_div_two_pos
  have hθ'_le_θ : θ' ≤ θ := min_le_left θ (Real.pi / 2)
  have hθ'_le_half : θ' ≤ Real.pi / 2 := min_le_right θ (Real.pi / 2)
  let S : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun i ↦ Subtype.val '' {y : AntipodalSphere (d + 1) | c y = i}
  let distToColor : Fin (d + 1) → AntipodalSphere (d + 1) → ℝ :=
    fun i x ↦ Metric.infDist x.1 (S i)
  have hdist_cont : ∀ i : Fin (d + 1), Continuous (distToColor i) :=
    fun i ↦ (Metric.continuous_infDist_pt (S i)).comp AntipodalSphere.continuous_val
  let gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hgen_mul : gen * gen = 1 := by decide
  have hgen_val : ∀ y : AntipodalSphere (d + 1), (gen • y).1 = -y.1 := fun y ↦ by
    rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide), neg_one_smul]
  let g : AntipodalSphere (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦
      distToColor j.castSucc x - distToColor j.castSucc (gen • x))
  have hg_cont : Continuous g := by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuous_iff, continuous_pi_iff]
    exact fun j ↦ (hdist_cont j.castSucc).sub
      ((hdist_cont j.castSucc).comp (AntipodalSphere.continuous_const_smul_antipodalSphere gen))
  have hg_odd : ∀ x : AntipodalSphere (d + 1), g (gen • x) = -g x := by
    intro x; ext j; have hinv : gen • (gen • x) = x := by rw [← mul_smul, hgen_mul, one_smul]
    simp only [g, PiLp.neg_apply, hinv]; ring
  have hex_zero : ∃ x : AntipodalSphere (d + 1), g x = 0 := by
    by_contra hnonzero; push Not at hnonzero
    let f : AntipodalSphere (d + 1) → AntipodalSphere d := fun x ↦
      ⟨‖g x‖⁻¹ • g x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnonzero x))]⟩
    have hf_cont : Continuous f := Continuous.subtype_mk (((continuous_norm.comp hg_cont).inv₀
      (fun x ↦ norm_ne_zero_iff.mpr (hnonzero x))).smul hg_cont) _
    have hf_eq : ∀ (a : Multiplicative (ZMod 2)) (x : AntipodalSphere (d + 1)),
        f (a • x) = a • f x := by
      intro a x; rcases (by revert a; decide : a = 1 ∨ a = gen) with rfl | rfl
      · simp
      · apply Subtype.ext
        rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide), neg_one_smul]
        simp only [f, hg_odd, smul_neg, norm_neg]
    exact (AntipodalSphere.borsukUlamFor d).false ⟨⟨f, hf_cont⟩, hf_eq⟩
  obtain ⟨x, hgx⟩ := hex_zero; set x' : AntipodalSphere (d + 1) := gen • x
  have hdist_eq : ∀ j : Fin d, distToColor j.castSucc x = distToColor j.castSucc x' := by
    intro j; have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp j) hgx
    simp only [g, PiLp.zero_apply, sub_eq_zero] at hj; exact hj
  have hmem_zero : ∀ (i : Fin (d + 1)) (u : AntipodalSphere (d + 1)),
      c u = i → distToColor i u = 0 := fun i u hcu ↦ Metric.infDist_zero_of_mem ⟨u, hcu, rfl⟩
  have hex_color : ∃ i : Fin (d + 1),
      distToColor i x = 0 ∧ distToColor i x' = 0 ∧ (S i).Nonempty := by
    by_cases hex_x : ∃ j : Fin d, c x = j.castSucc
    · obtain ⟨j, hj⟩ := hex_x
      exact ⟨j.castSucc, hmem_zero j.castSucc x hj,
        (hdist_eq j).symm.trans (hmem_zero j.castSucc x hj), ⟨x.1, x, hj, rfl⟩⟩
    · by_cases hex_x' : ∃ j : Fin d, c x' = j.castSucc
      · obtain ⟨j, hj⟩ := hex_x'
        exact ⟨j.castSucc, (hdist_eq j).trans (hmem_zero j.castSucc x' hj),
          hmem_zero j.castSucc x' hj, ⟨x'.1, x', hj, rfl⟩⟩
      · have hcx_last : c x = Fin.last d :=
          Fin.lastCases (motive := fun k ↦ c x = k → c x = Fin.last d)
            (fun h ↦ h) (fun j h ↦ absurd ⟨j, h⟩ hex_x) (c x) rfl
        have hcx'_last : c x' = Fin.last d :=
          Fin.lastCases (motive := fun k ↦ c x' = k → c x' = Fin.last d)
            (fun h ↦ h) (fun j h ↦ absurd ⟨j, h⟩ hex_x') (c x') rfl
        exact ⟨Fin.last d, hmem_zero (Fin.last d) x hcx_last,
          hmem_zero (Fin.last d) x' hcx'_last, ⟨x.1, x, hcx_last, rfl⟩⟩
  obtain ⟨i, hix, hix', hSi⟩ := hex_color
  obtain ⟨_, ⟨(u : AntipodalSphere (d + 1)), hcu, rfl⟩, hu⟩ :=
    exists_near_mem_of_infDist_zero hSi hix (half_pos hθ'_pos)
  obtain ⟨_, ⟨(v : AntipodalSphere (d + 1)), hcv, rfl⟩, hv⟩ :=
    exists_near_mem_of_infDist_zero hSi hix' (half_pos hθ'_pos)
  have hu_lt := hu u rfl; have hv_lt := hv v rfl
  have htri1 : sphereAngularDist x x' ≤ sphereAngularDist x u + sphereAngularDist u x' :=
    InnerProductGeometry.angle_le_angle_add_angle x.1 u.1 x'.1
  have htri2 : sphereAngularDist u x' ≤ sphereAngularDist u v + sphereAngularDist v x' :=
    InnerProductGeometry.angle_le_angle_add_angle u.1 v.1 x'.1
  have hv_comm : sphereAngularDist v x' = sphereAngularDist x' v :=
    InnerProductGeometry.angle_comm v.1 x'.1
  have hpi : sphereAngularDist x x' = Real.pi := sphereAngularDist_self_neg x
  have huv_pos : 0 < sphereAngularDist u v := by linarith [Real.pi_pos]
  have hne : u ≠ v := by
    intro heq; subst heq
    rw [sphereAngularDist_def,
      InnerProductGeometry.angle_self (antipodalSphere_ne_zero u)] at huv_pos
    exact lt_irrefl 0 huv_pos
  exact c.valid ⟨hne, by linarith⟩ (hcu.trans hcv.symm)

/-! ### 2. de Bruijn–Erdős Finite Subgraph Extraction -/

/-- By Tychonoff compactness of the coloring space `V → Fin k`, a graph `G` is `k`-colorable
whenever every finite induced subgraph of `G` is `k`-colorable. -/
theorem colorable_of_forall_finset_induce {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable k) : G.Colorable k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isEmpty_or_nonempty V with hemp | ⟨⟨v⟩⟩
    · exact ⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩⟩
    · obtain ⟨c⟩ := h {v}; exact Fin.elim0 (c ⟨v, Finset.mem_singleton_self v⟩)
  · let E := {p : V × V // G.Adj p.1 p.2}
    let F : E → Set (V → Fin k) := fun e ↦ {f | f e.1.1 ≠ f e.1.2}
    have hF_closed : ∀ e : E, IsClosed (F e) := fun e ↦ isOpen_compl_iff.mp <| by
      have hc : (F e)ᶜ = ⋃ c : Fin k,
          ((fun f : V → Fin k ↦ f e.1.1) ⁻¹' {c}) ∩ ((fun f : V → Fin k ↦ f e.1.2) ⁻¹' {c}) := by
        ext f; simp [F, eq_comm]
      rw [hc]; exact isOpen_iUnion fun c ↦
        ((isOpen_discrete {c}).preimage (continuous_apply e.1.1)).inter
          ((isOpen_discrete {c}).preimage (continuous_apply e.1.2))
    have hnonempty : (⋂ e : E, F e).Nonempty := by
      simpa using isCompact_univ.inter_iInter_nonempty F hF_closed fun t ↦ by
        let s : Finset V := t.biUnion (fun e ↦ {e.1.1, e.1.2}); obtain ⟨c⟩ := h s
        let f : V → Fin k := fun v ↦ if hv : v ∈ s then c ⟨v, hv⟩ else ⟨0, hk⟩
        refine ⟨f, Set.mem_univ _, Set.mem_iInter₂.mpr fun e het ↦ ?_⟩
        have h1 : e.1.1 ∈ s := Finset.mem_biUnion.mpr ⟨e, het, by simp⟩
        have h2 : e.1.2 ∈ s := Finset.mem_biUnion.mpr ⟨e, het, by simp⟩
        change f e.1.1 ≠ f e.1.2; simp only [f, dite_eq_left h1, dite_eq_left h2]; exact c.valid e.2
    obtain ⟨f, hf⟩ := hnonempty
    exact ⟨⟨f, fun {u v} huv ↦ Set.mem_iInter.mp hf ⟨(u, v), huv⟩⟩⟩

/-- For every `d : ℕ`, `θ > 0`, and `C ≤ d + 1`, there exists a finite subset `X` of the unit
sphere $S^d$ such that the induced Borsuk graph `borsukGraph d θ` on `X` is not `C`-colorable. -/
theorem exists_finset_not_colorable_borsukGraph (d : ℕ) {θ : ℝ} (hθ : 0 < θ) (C : ℕ)
    (hC : C ≤ d + 1) :
    ∃ X : Finset (AntipodalSphere (d + 1)),
      ¬ ((borsukGraph d θ).induce (X : Set (AntipodalSphere (d + 1)))).Colorable C := by
  by_contra hall; push Not at hall
  have hcol : (borsukGraph d θ).Colorable (d + 1) := by
    refine colorable_of_forall_finset_induce (borsukGraph d θ) (d + 1) fun s ↦ ?_
    obtain ⟨c⟩ := hall s
    exact ⟨⟨fun v ↦ Fin.castLE hC (c v), fun hab ↦ (Fin.castLE_injective hC).ne (c.valid hab)⟩⟩
  exact not_colorable_borsukGraph d hθ hcol

/-! ### 3. Regular Spherical Cap Cover of Finite Induced Borsuk Graphs -/

private noncomputable def capFinset {d : ℕ} (X : Finset (AntipodalSphere (d + 1))) (θ : ℝ)
    (y : AntipodalSphere (d + 1)) : Finset X := by
  classical
  exact Finset.univ.filter (fun x : X ↦ sphereAngularDist x.1 y < (Real.pi - θ) / 2)

private lemma mem_capFinset_iff {d : ℕ} (X : Finset (AntipodalSphere (d + 1))) (θ : ℝ)
    (y : AntipodalSphere (d + 1)) (x : X) :
    x ∈ capFinset X θ y ↔ sphereAngularDist x.1 y < (Real.pi - θ) / 2 := by
  classical
  simp [capFinset]

private lemma isIndepSet_capFinset {d : ℕ} (X : Finset (AntipodalSphere (d + 1))) (θ : ℝ)
    (y : AntipodalSphere (d + 1)) :
    ((borsukGraph d θ).induce (X : Set (AntipodalSphere (d + 1)))).IsIndepSet
      (capFinset X θ y : Set X) := by
  intro x₁ hx₁ x₂ hx₂ _ hadj
  have h1 := (mem_capFinset_iff X θ y x₁).mp hx₁; have h2 := (mem_capFinset_iff X θ y x₂).mp hx₂
  have hadj' : Real.pi - θ ≤ sphereAngularDist x₁.1 x₂.1 := hadj.2
  have htri : sphereAngularDist x₁.1 x₂.1 ≤ sphereAngularDist x₁.1 y + sphereAngularDist y x₂.1 :=
    InnerProductGeometry.angle_le_angle_add_angle x₁.1.1 y.1 x₂.1.1
  have hcomm : sphereAngularDist y x₂.1 = sphereAngularDist x₂.1 y :=
    InnerProductGeometry.angle_comm y.1 x₂.1.1
  linarith

private lemma ncard_mem_finset_eq {α : Type*} [Fintype α]
    {X : Type*} [DecidableEq X] (I : α → Finset X) (x : X) :
    {r : α | x ∈ I r}.ncard = (Finset.univ.filter (fun r : α ↦ x ∈ I r)).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext r; simp

private lemma exists_indepSet_cover_borsukGraph_zero {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∀ X : Finset (AntipodalSphere 1),
        ∃ (m : ℕ) (I : Fin m → Finset X),
          0 < m ∧
          (∀ r : Fin m, ((borsukGraph 0 θ).induce (X : Set (AntipodalSphere 1))).IsIndepSet
            (I r : Set X)) ∧
          (∀ x : X, (1 / (2 + η)) * (m : ℝ) ≤ ({r : Fin m | x ∈ I r}.ncard : ℝ)) := by
  classical
  refine ⟨Real.pi / 2, ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩, fun X ↦ ?_⟩
  let I : Fin 2 → Finset X := fun r ↦
    if r = 0 then Finset.univ.filter (fun x : X ↦ 0 < x.1.1 0)
    else Finset.univ.filter (fun x : X ↦ x.1.1 0 < 0)
  refine ⟨2, I, Nat.two_pos, fun r ↦ ?_, fun x ↦ ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hne _
    have hsq1 : x₁.1.1 0 ^ 2 = 1 := AntipodalSphere.sq_head_sphere_one x₁.1
    have hsq2 : x₂.1.1 0 ^ 2 = 1 := AntipodalSphere.sq_head_sphere_one x₂.1
    have heq0 : x₁.1.1 0 = x₂.1.1 0 := by
      fin_cases r <;> simp only [I, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂ <;>
        nlinarith
    apply hne; apply Subtype.ext; apply AntipodalSphere.ext; intro i; fin_cases i; exact heq0
  · have hsq : x.1.1 0 ^ 2 = 1 := AntipodalSphere.sq_head_sphere_one x.1
    have hcard : (Finset.univ.filter (fun r : Fin 2 ↦ x ∈ I r)).card = 1 := by
      rcases lt_trichotomy (x.1.1 0) 0 with hneg | hzero | hpos
      · have hset : Finset.univ.filter (fun r : Fin 2 ↦ x ∈ I r) = {1} := by
          ext r; fin_cases r <;> simp [I, hneg]; linarith
        rw [hset, Finset.card_singleton]
      · simp [hzero] at hsq
      · have hset : Finset.univ.filter (fun r : Fin 2 ↦ x ∈ I r) = {0} := by
          ext r; fin_cases r <;> simp [I, hpos]; linarith
        rw [hset, Finset.card_singleton]
    rw [ncard_mem_finset_eq, hcard, Nat.cast_one, Nat.cast_two, one_div_mul_eq_div,
      div_le_one (by linarith)]
    linarith

private noncomputable def latMeasure (d : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).withDensity
    (fun t ↦ ENNReal.ofReal (Real.sin t ^ (d - 1)))

private lemma isFiniteMeasure_latMeasure (d : ℕ) : IsFiniteMeasure (latMeasure d) := ⟨by
  rw [latMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t ^ (d - 1))
    _ ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ≥0∞) :=
      setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_one ▸
        ENNReal.ofReal_le_ofReal (pow_le_one₀
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le) (Real.sin_le_one t))
    _ = volume (Set.Ioo (0 : ℝ) Real.pi) := by simp
    _ < ⊤ := measure_Ioo_lt_top⟩

private noncomputable def eqSphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

private lemma eqSphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < eqSphereArea d := by
  unfold eqSphereArea; have hd' : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  positivity

private lemma toSphere_real_openSphericalCap_eq {d : ℕ} (hd : 1 ≤ d)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (r : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real
      (Metric.openSphericalCap (x₀ : EuclideanSpace ℝ (Fin (d + 1))) r) =
      eqSphereArea d * (latMeasure d).real {t : ℝ | r < Real.cos t} := by
  have : IsFiniteMeasure (latMeasure d) := isFiniteMeasure_latMeasure d
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hdimE : Module.finrank ℝ E = d + 1 := finrank_euclideanSpace_fin
  have hdim2 : 2 ≤ Module.finrank ℝ E := by omega
  have hmp := Metric.measurePreserving_polarSphere hdim2 x₀
  have hopen : MeasurableSet (Metric.openSphericalCap (x₀ : E) r) :=
    (Metric.isOpen_openSphericalCap (x₀ : E) r).measurableSet
  have hpre_meas : MeasurableSet
      ((Metric.polarSphere x₀) ⁻¹' Metric.openSphericalCap (x₀ : E) r) := hmp.measurable hopen
  have hpol_eq : Metric.polarMeasure x₀ =
      (volume : Measure (ℝ ∙ (x₀ : E))ᗮ).toSphere.prod (latMeasure d) := by
    rw [Metric.polarMeasure_def]; congr 2; ext t; simp
  have hmeas_eq : ((volume : Measure E).toSphere) (Metric.openSphericalCap (x₀ : E) r) =
      ENNReal.ofReal (eqSphereArea d) * latMeasure d {t : ℝ | r < Real.cos t} := by
    rw [← hmp.measure_preimage hopen.nullMeasurableSet, hpol_eq, Measure.prod_apply hpre_meas]
    have hfiber : ∀ φ : Metric.sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1,
        latMeasure d (Prod.mk φ ⁻¹'
          ((Metric.polarSphere x₀) ⁻¹' Metric.openSphericalCap (x₀ : E) r)) =
          latMeasure d {t : ℝ | r < Real.cos t} := fun φ ↦ by
      congr 1; ext t
      simp only [Set.mem_preimage, Metric.mem_openSphericalCap, Metric.inner_polarSphere_self,
        Set.mem_ofPred_eq]
    simp_rw [hfiber, lintegral_const]
    have hdimW : Module.finrank ℝ (ℝ ∙ (x₀ : E))ᗮ = d := by
      have hx0 : (x₀ : E) ≠ 0 := by
        intro h0; have hn := norm_eq_of_mem_sphere x₀
        rw [h0, norm_zero] at hn; exact zero_ne_one hn
      have hsum := (ℝ ∙ (x₀ : E)).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hx0, hdimE] at hsum; omega
    rw [TauCeti.toSphere_volume_apply_univ, hdimW, eqSphereArea, mul_comm]
  rw [Measure.real, hmeas_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_of_lt (eqSphereArea_pos hd))]
  rfl

private lemma toSphere_real_univ_pos (d : ℕ) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real Set.univ := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, hdim, ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma toSphere_real_openHemisphere_eq_half {d : ℕ} (hd : 1 ≤ d)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real
      (Metric.openHemisphere (x₀ : EuclideanSpace ℝ (Fin (d + 1)))) =
      (1 / 2) * ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real Set.univ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have huniv_cap : Metric.openSphericalCap (x₀ : E) (-2) = Set.univ :=
    Metric.openSphericalCap_eq_univ_of_lt_neg_one x₀ (by norm_num)
  have hcos_univ : {t : ℝ | (-2 : ℝ) < Real.cos t} = Set.univ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; linarith [Real.neg_one_le_cos t]
  have h1 := toSphere_real_openSphericalCap_eq hd x₀ 0
  have h2 := toSphere_real_openSphericalCap_eq hd x₀ (-2)
  rw [huniv_cap, hcos_univ] at h2; rw [Metric.openHemisphere_def, h1, h2]
  have hlat_half : latMeasure d Set.univ = 2 * latMeasure d {t : ℝ | (0 : ℝ) < Real.cos t} := by
    let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.sin t ^ (d - 1))
    have hf_meas : Measurable f := (Real.continuous_sin.measurable.pow_const _).ennreal_ofReal
    have hcos_meas : MeasurableSet {t : ℝ | (0 : ℝ) < Real.cos t} :=
      (isOpen_lt continuous_const Real.continuous_cos).measurableSet
    have hinter1 : {t : ℝ | (0 : ℝ) < Real.cos t} ∩ Set.Ioo (0 : ℝ) Real.pi =
        Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine ⟨fun ⟨hcos, h0, hpi⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hhalf⟩ ↦
        ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩, h0, by linarith⟩⟩
      by_contra hge; push Not at hge
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)]
    have hlat_pos : latMeasure d {t : ℝ | (0 : ℝ) < Real.cos t} =
        ∫⁻ t in Set.Ioo (0 : ℝ) (Real.pi / 2), f t ∂volume := by
      rw [latMeasure, withDensity_apply _ hcos_meas, Measure.restrict_restrict hcos_meas, hinter1]
    have hsymm : ∫⁻ t in Set.Ioo (Real.pi / 2) Real.pi, f t ∂volume =
        ∫⁻ t in Set.Ioo (0 : ℝ) (Real.pi / 2), f t ∂volume := by
      have hmp := Measure.measurePreserving_sub_left volume Real.pi
      have hemb := (Homeomorph.subLeft Real.pi).measurableEmbedding
      have hpre : (fun t : ℝ ↦ Real.pi - t) ⁻¹' Set.Ioo (0 : ℝ) (Real.pi / 2) =
          Set.Ioo (Real.pi / 2) Real.pi := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith
      rw [← hpre, ← lintegral_indicator measurableSet_Ioo,
        ← hmp.lintegral_comp_emb hemb, ← lintegral_indicator (hpre ▸ measurableSet_Ioo)]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht' : Real.pi - t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)
      · have h1 := Set.indicator_of_mem
          (show t ∈ (fun t ↦ Real.pi - t) ⁻¹' Set.Ioo 0 (Real.pi / 2) from ht') f
        rw [h1, Set.indicator_of_mem ht']; simp [f, Real.sin_pi_sub]
      · have h1 := Set.indicator_of_notMem
          (show t ∉ (fun t ↦ Real.pi - t) ⁻¹' Set.Ioo 0 (Real.pi / 2) from ht') f
        rw [h1, Set.indicator_of_notMem ht']
    have hae_eq : (Set.Ioo (0 : ℝ) Real.pi).indicator f =ᵐ[volume]
        fun t ↦ (Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator f t +
          (Set.Ioo (Real.pi / 2) Real.pi).indicator f t := by
      refine (ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ Real.pi / 2} = 0)).mono fun t ht ↦ ?_
      by_cases h1t : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)
      · have h2t : t ∉ Set.Ioo (Real.pi / 2) Real.pi := fun h2 ↦ by linarith [h1t.2, h2.1]
        have h3t : t ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨h1t.1, by linarith [h1t.2, Real.pi_pos]⟩
        simp [h1t, h2t, h3t]
      · by_cases h2t : t ∈ Set.Ioo (Real.pi / 2) Real.pi
        · have h3t : t ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith [h2t.1, Real.pi_pos], h2t.2⟩
          simp [h1t, h2t, h3t]
        · have h3t : t ∉ Set.Ioo (0 : ℝ) Real.pi := by
            rintro ⟨h0, hpi⟩
            rcases lt_trichotomy t (Real.pi / 2) with hlt | rfl | hgt
            · exact h1t ⟨h0, hlt⟩
            · exact ht rfl
            · exact h2t ⟨hgt, hpi⟩
          simp [h1t, h2t, h3t]
    rw [latMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_indicator measurableSet_Ioo, lintegral_congr_ae hae_eq,
      lintegral_add_left (hf_meas.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo, hsymm]
    change ∫⁻ t in Set.Ioo 0 (Real.pi / 2), f t ∂volume +
      ∫⁻ t in Set.Ioo 0 (Real.pi / 2), f t ∂volume = 2 * latMeasure d {t : ℝ | (0 : ℝ) < Real.cos t}
    rw [hlat_pos, two_mul]
  rw [Measure.real, Measure.real, hlat_half, ENNReal.toReal_mul, ENNReal.toReal_ofNat]; ring

private noncomputable def sphereCapSet {d : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (θ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {y | Metric.sphericalDist x y < (Real.pi - θ) / 2}

private lemma exists_theta_cap_measure_gt {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (1 / (2 + η)) * ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real
          Set.univ < ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real
            (sphereCapSet x θ) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let e₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩
  let θSeq : ℕ → ℝ := fun n ↦ Real.pi / ((n : ℝ) + 2)
  have hθSeq_mem : ∀ n : ℕ, θSeq n ∈ Set.Ioo (0 : ℝ) Real.pi := by
    intro n; have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos Real.pi_pos hn, ?_⟩; rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  let U : ℕ → Set (Metric.sphere (0 : E) 1) :=
    fun n ↦ Metric.openSphericalCap (e₀ : E) (Real.cos ((Real.pi - θSeq n) / 2))
  have hU_mono : Monotone U := by
    intro a b hab; refine Metric.openSphericalCap_anti (e₀ : E) ?_
    have hab' : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
    have hθ_le : θSeq b ≤ θSeq a := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hab'
    have ha_mem := hθSeq_mem a; have hb_mem := hθSeq_mem b
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [ha_mem.1, ha_mem.2, Real.pi_pos])
      (by linarith [hb_mem.1, hb_mem.2, Real.pi_pos]) (by linarith)
  have hU_union : (⋃ n : ℕ, U n) = Metric.openHemisphere (e₀ : E) := by
    ext y; simp only [Set.mem_iUnion, U, Metric.mem_openSphericalCap, Metric.mem_openHemisphere]
    constructor
    · rintro ⟨n, hn⟩; have hmem := hθSeq_mem n
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, hmem.2, Real.pi_pos],
        by linarith [hmem.1, hmem.2, Real.pi_pos]⟩).trans hn
    · intro hy
      have hlim_den : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hlim_arg : Tendsto (fun n : ℕ ↦ (Real.pi - θSeq n) / 2) atTop (𝓝 (Real.pi / 2)) := by
        simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlim_den)).div_const 2
      have hlim_cos : Tendsto (fun n : ℕ ↦ Real.cos ((Real.pi - θSeq n) / 2)) atTop (𝓝 0) := by
        have hcomp := (Real.continuous_cos.tendsto (Real.pi / 2)).comp hlim_arg
        simpa [Function.comp_def, Real.cos_pi_div_two] using hcomp
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp ((tendsto_order.mp hlim_cos).2 ⟪(y : E), (e₀ : E)⟫ hy)
      exact ⟨N, hN N le_rfl⟩
  have htendsto : Tendsto (fun n : ℕ ↦ μS.real (U n)) atTop
      (𝓝 (μS.real (Metric.openHemisphere (e₀ : E)))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μS) hU_mono; rw [hU_union] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top μS _)).comp h1
  have huniv_pos : 0 < μS.real Set.univ := toSphere_real_univ_pos d
  have htarget_lt :
      (1 / (2 + η)) * μS.real Set.univ < μS.real (Metric.openHemisphere (e₀ : E)) := by
    rw [toSphere_real_openHemisphere_eq_half hd e₀]
    have hfrac : 1 / (2 + η) < (1 / 2 : ℝ) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact mul_lt_mul_of_pos_right hfrac huniv_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htendsto).1 _ htarget_lt)
  refine ⟨θSeq N, hθSeq_mem N, fun x ↦ ?_⟩
  have hθN := hθSeq_mem N
  have hset_eq : sphereCapSet x (θSeq N) =
      Metric.openSphericalCap (x : E) (Real.cos ((Real.pi - θSeq N) / 2)) := by
    ext y; simp only [sphereCapSet, Set.mem_ofPred_eq, Metric.mem_openSphericalCap]
    have hr0 : 0 ≤ (Real.pi - θSeq N) / 2 := by linarith [hθN.1, hθN.2, Real.pi_pos]
    have hrpi : (Real.pi - θSeq N) / 2 ≤ Real.pi := by linarith [hθN.1, hθN.2, Real.pi_pos]
    have hinner_mem : ⟪(x : E), (y : E)⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.mem_Icc.mpr <| abs_le.mp <| by
        simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : E) (y : E)
    have hcos_mem : Real.cos ((Real.pi - θSeq N) / 2) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hiff := Real.strictAntiOn_arccos.lt_iff_gt hinner_mem hcos_mem
    rw [Real.arccos_cos hr0 hrpi] at hiff; rw [Metric.sphericalDist_def, hiff, real_inner_comm]
  have hN' := hN N le_rfl; dsimp only [μS, U] at hN'
  rw [hset_eq, toSphere_real_openSphericalCap_eq hd x _,
    ← toSphere_real_openSphericalCap_eq hd e₀ _]
  exact hN'

private lemma exists_indepSet_cover_of_cap_measure_bound {d : ℕ} {η : ℝ} (hη : 0 < η)
    {θ : ℝ} (_hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (X : Finset (AntipodalSphere (d + 1)))
    (hcap : ∀ x : X,
      (1 / (2 + η)) * ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real
        Set.univ < ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).real
          (sphereCapSet (toSpherePt x.1) θ)) :
    ∃ (m : ℕ) (I : Fin m → Finset X),
      0 < m ∧
      (∀ r : Fin m, ((borsukGraph d θ).induce (X : Set (AntipodalSphere (d + 1)))).IsIndepSet
        (I r : Set X)) ∧
      (∀ x : X, (1 / (2 + η)) * (m : ℝ) ≤ ({r : Fin m | x ∈ I r}.ncard : ℝ)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  have huniv_pos : 0 < μS.real Set.univ := toSphere_real_univ_pos d
  let capOf : Metric.sphere (0 : E) 1 → Finset X :=
    fun y ↦ Finset.univ.filter (fun x : X ↦ y ∈ sphereCapSet (toSpherePt x.1) θ)
  let fiber : Finset X → Set (Metric.sphere (0 : E) 1) := fun S ↦ {y | capOf y = S}
  have hcap_meas : ∀ x : X, MeasurableSet (sphereCapSet (toSpherePt x.1) θ) := fun x ↦
    (isOpen_lt (Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id))
      continuous_const).measurableSet
  have hfiber_meas : ∀ S : Finset X, MeasurableSet (fiber S) := by
    intro S
    have heq : fiber S =
        (⋂ x ∈ S, sphereCapSet (toSpherePt x.1) θ) ∩
          (⋂ x ∈ (Finset.univ \ S), (sphereCapSet (toSpherePt x.1) θ)ᶜ) := by
      ext y
      simp only [fiber, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.ext_iff, capOf, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨fun x hx ↦ (h x).mpr hx, fun x hx hm ↦ hx ((h x).mp hm)⟩,
        fun ⟨h1, h2⟩ x ↦ ⟨fun hm ↦ by_contra fun hx ↦ h2 x hx hm, fun hx ↦ h1 x hx⟩⟩
    rw [heq]
    exact (Finset.measurableSet_biInter S fun x _ ↦ hcap_meas x).inter
      (Finset.measurableSet_biInter (Finset.univ \ S) fun x _ ↦ (hcap_meas x).compl)
  have hdisj : (Set.univ : Set (Finset X)).PairwiseDisjoint fiber := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv_eq : (⋃ S ∈ (Finset.univ : Finset (Finset X)), fiber S) = Set.univ := by
    ext y; simp [fiber]
  have hsum_univ : ∑ S : Finset X, μS.real (fiber S) = μS.real Set.univ := by
    rw [← measureReal_biUnion_finset (hdisj.subset (Set.subset_univ _))
      (fun S _ ↦ hfiber_meas S) (fun S _ ↦ measure_ne_top μS _), huniv_eq]
  have hsum_x : ∀ x : X,
      ∑ S ∈ Finset.univ.filter (fun S : Finset X ↦ x ∈ S), μS.real (fiber S) =
        μS.real (sphereCapSet (toSpherePt x.1) θ) := by
    intro x; rw [← measureReal_biUnion_finset (hdisj.subset (Set.subset_univ _))
      (fun S _ ↦ hfiber_meas S) (fun S _ ↦ measure_ne_top μS _)]
    congr 1; ext y
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, fiber,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨S, hxS, hcapy⟩ ↦ ?_,
      fun hmem ↦ ⟨capOf y, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩, rfl⟩⟩
    have hmem' : x ∈ capOf y := hcapy ▸ hxS; exact (Finset.mem_filter.mp hmem').2
  let ℱ : Finset (Finset X) := Finset.univ.filter (fun S : Finset X ↦ 0 < μS.real (fiber S))
  have hℱ_sum : ∑ S ∈ ℱ, μS.real (fiber S) = μS.real Set.univ := by
    rw [← hsum_univ]; refine Finset.sum_subset (Finset.subset_univ ℱ) fun S _ hnot ↦ ?_
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot measureReal_nonneg
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hℱ_sum; linarith
  let α : ℝ := if hX : X.Nonempty then
    have _ : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
    (Finset.univ : Finset X).inf' Finset.univ_nonempty
      (fun x : X ↦ μS.real (sphereCapSet (toSpherePt x.1) θ) / μS.real Set.univ) else 1
  have hα_gt : 1 / (2 + η) < α := by
    dsimp only [α]; split_ifs with hX
    · rw [Finset.lt_inf'_iff]; intro x _; rw [lt_div_iff₀ huniv_pos]; exact hcap x
    · rw [div_lt_one (by linarith)]; linarith
  have hα_le : ∀ x : X,
      α ≤ ∑ S ∈ ℱ.filter (fun S : Finset X ↦ x ∈ S), (μS.real (fiber S) / μS.real Set.univ) := by
    intro x; have hX : X.Nonempty := ⟨x.1, x.2⟩
    have hα_le_x : α ≤ μS.real (sphereCapSet (toSpherePt x.1) θ) / μS.real Set.univ := by
      dsimp only [α]; rw [dite_eq_left hX]; exact Finset.inf'_le _ (Finset.mem_univ x)
    refine hα_le_x.trans ?_; rw [← hsum_x x, Finset.sum_div]
    refine le_of_eq (Eq.symm (Finset.sum_subset
      (fun S hS ↦ by simp only [ℱ, Finset.mem_filter] at hS ⊢; exact ⟨Finset.mem_univ _, hS.2⟩)
      fun S hS hnot ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, hS, and_true, not_lt] at hnot
    simp [le_antisymm hnot measureReal_nonneg]
  have hgap : 0 < (2 + η) * α - 1 := by
    have h1 : 1 < (2 + η) * α := (div_lt_iff₀' (by linarith)).mp hα_gt; linarith
  let M : ℕ := max 1 (Nat.ceil ((ℱ.card : ℝ) / ((2 + η) * α - 1)))
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hM_bound : (ℱ.card : ℝ) ≤ ((2 + η) * α - 1) * (M : ℝ) :=
    (div_le_iff₀' hgap).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
  let w : Finset X → ℕ := fun S ↦ Nat.ceil ((M : ℝ) * (μS.real (fiber S) / μS.real Set.univ))
  have hw_pos : ∀ S ∈ ℱ, 1 ≤ w S := by
    intro S hS; simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Nat.one_le_iff_ne_zero]; intro h0
    have hle : (M : ℝ) * (μS.real (fiber S) / μS.real Set.univ) ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith [show (0 : ℝ) < (M : ℝ) * (μS.real (fiber S) / μS.real Set.univ) by positivity]
  let Idx := Σ S : {S : Finset X // S ∈ ℱ}, Fin (w S.1); let m : ℕ := Fintype.card Idx
  have hm_eq : m = ∑ S ∈ ℱ, w S := by
    simp only [m, Idx, Fintype.card_sigma, Fintype.card_fin]; exact Finset.sum_coe_sort ℱ w
  have hm_pos : 0 < m := by
    rw [hm_eq]; obtain ⟨S₀, hS₀⟩ := hℱ_ne
    exact lt_of_lt_of_le (hw_pos S₀ hS₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hS₀)
  have hm_upper : (m : ℝ) ≤ (M : ℝ) + (ℱ.card : ℝ) := by
    rw [hm_eq, Nat.cast_sum]; calc ∑ S ∈ ℱ, (w S : ℝ)
      _ ≤ ∑ S ∈ ℱ, ((M : ℝ) * (μS.real (fiber S) / μS.real Set.univ) + 1) :=
        Finset.sum_le_sum fun S _ ↦ le_of_lt (Nat.ceil_lt_add_one (by positivity))
      _ = (M : ℝ) * ((∑ S ∈ ℱ, μS.real (fiber S)) / μS.real Set.univ) + (ℱ.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      _ = (M : ℝ) + (ℱ.card : ℝ) := by rw [hℱ_sum, div_self huniv_pos.ne', mul_one]
  let e : Fin m ≃ Idx := (Fintype.equivFin Idx).symm; let I : Fin m → Finset X := fun r ↦ (e r).1.1
  refine ⟨m, I, hm_pos, fun r ↦ ?_, fun x ↦ ?_⟩
  · have hmemℱ : (e r).1.1 ∈ ℱ := (e r).1.2
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hmemℱ
    have hne_empty : (fiber (e r).1.1).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hmemℱ
    obtain ⟨y, hy⟩ := hne_empty; let yA : AntipodalSphere (d + 1) := ⟨y.1, y.2⟩
    have hcapy : capFinset X θ yA = I r := by
      rw [← show capOf y = I r from hy]; ext x
      simp only [capFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        sphereAngularDist_eq_sphericalDist]
      dsimp only [capOf]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl
    rw [← hcapy]; exact isIndepSet_capFinset X θ yA
  · have hcard_eq : (Finset.univ.filter (fun r : Fin m ↦ x ∈ I r)).card =
        ∑ S ∈ ℱ.filter (fun S : Finset X ↦ x ∈ S), w S := by
      have hbij : (Finset.univ.filter (fun r : Fin m ↦ x ∈ I r)).card =
          (Finset.univ.filter (fun p : Idx ↦ x ∈ p.1.1)).card :=
        Finset.card_bij (fun r _ ↦ e r) (fun _ hr ↦ by simpa [I] using hr)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun p hp ↦ ⟨e.symm p, by simpa [I] using hp, e.apply_symm_apply p⟩)
      rw [hbij, Finset.card_filter]
      have hsigma : ∑ p : Idx, (if x ∈ p.1.1 then 1 else 0) =
          ∑ S : {S : Finset X // S ∈ ℱ}, if x ∈ S.1 then w S.1 else 0 :=
        (Fintype.sum_sigma (fun p : Idx ↦ if x ∈ p.1.1 then 1 else 0)).trans
          (Finset.sum_congr rfl fun S _ ↦ by by_cases hx : x ∈ S.1 <;> simp [hx])
      rw [hsigma, Finset.sum_coe_sort ℱ (fun S ↦ if x ∈ S then w S else 0), ← Finset.sum_filter]
    rw [ncard_mem_finset_eq, hcard_eq, Nat.cast_sum]
    have hsum_ge : (M : ℝ) * α ≤ ∑ S ∈ ℱ.filter (fun S : Finset X ↦ x ∈ S), (w S : ℝ) := by
      calc (M : ℝ) * α
        _ ≤ (M : ℝ) * ∑ S ∈ ℱ.filter (fun S : Finset X ↦ x ∈ S),
              (μS.real (fiber S) / μS.real Set.univ) :=
          mul_le_mul_of_nonneg_left (hα_le x) (Nat.cast_nonneg M)
        _ = ∑ S ∈ ℱ.filter (fun S : Finset X ↦ x ∈ S),
              (M : ℝ) * (μS.real (fiber S) / μS.real Set.univ) := Finset.mul_sum _ _ _
        _ ≤ ∑ S ∈ ℱ.filter (fun S : Finset X ↦ x ∈ S), (w S : ℝ) :=
          Finset.sum_le_sum fun S _ ↦ Nat.le_ceil _
    have hdiv_le : (1 / (2 + η)) * (m : ℝ) ≤ (M : ℝ) * α := by
      rw [one_div_mul_eq_div, div_le_iff₀' (by linarith)]; linarith
    exact hdiv_le.trans hsum_ge

/-- For every dimension `d : ℕ` and `η > 0`, there exists an angular margin `θ ∈ (0, π)` such
that every finite subset `X ⊆ S^d` admits a finite regular cover by independent sets of
`borsukGraph d θ` in which every vertex of `X` appears in at least a `1 / (2 + η)` fraction of
the cover sets. -/
theorem exists_indepSet_cover_borsukGraph (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∀ X : Finset (AntipodalSphere (d + 1)),
        ∃ (m : ℕ) (I : Fin m → Finset X),
          0 < m ∧
          (∀ r : Fin m, ((borsukGraph d θ).induce (X : Set (AntipodalSphere (d + 1)))).IsIndepSet
            (I r : Set X)) ∧
          (∀ x : X, (1 / (2 + η)) * (m : ℝ) ≤ ({r : Fin m | x ∈ I r}.ncard : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact exists_indepSet_cover_borsukGraph_zero hη
  · obtain ⟨θ, hθ, hcap⟩ := exists_theta_cap_measure_gt hd hη
    exact ⟨θ, hθ, fun X ↦
      exists_indepSet_cover_of_cap_measure_bound hη hθ X (fun x ↦ hcap (toSpherePt x.1))⟩

/-! ### 4. High-Odd-Girth Template Blow-Up Construction -/

private abbrev GadgetVert (X : Type*) (k m : ℕ) : Type _ :=
  X ⊕ ((Fin k × Fin 2 × Fin m) ⊕ Fin (k * m))

private def gadgetGraph {X : Type*} (k m : ℕ) (I : Fin m → Finset X) :
    SimpleGraph (GadgetVert X k m) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr (Sum.inl (_, _, r)) => x ∈ I r
    | Sum.inr (Sum.inl (_, _, r)), Sum.inl x => x ∈ I r
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
    | _, _ => False
  symm := ⟨fun u v ↦ by
    rcases u with x | ⟨⟨a, b, r⟩ | z⟩ <;> rcases v with x' | ⟨⟨a', b', r'⟩ | z'⟩ <;> simp⟩
  loopless := ⟨fun u ↦ by rcases u with x | ⟨⟨a, b, r⟩ | z⟩ <;> simp⟩

private lemma gadgetGraph_degree_ge {X : Type*} [Fintype X] {k m : ℕ}
    {η ζ : ℝ} (hη : 0 < η)
    (hηζ : 1 / 3 - ζ ≤ (1 / (2 + η)) * (1 / (3 / 2 + η)))
    (hX_card : (Fintype.card X : ℝ) ≤ η * ((2 * k * m : ℕ) : ℝ))
    {I : Fin m → Finset X} [DecidableRel (gadgetGraph k m I).Adj]
    (hcov : ∀ x : X, (1 / (2 + η)) * (m : ℝ) ≤ ({r : Fin m | x ∈ I r}.ncard : ℝ))
    (v : GadgetVert X k m) :
    (1 / 3 - ζ) * (Fintype.card (GadgetVert X k m) : ℝ) ≤ ((gadgetGraph k m I).degree v : ℝ) := by
  classical
  have hcardG : (Fintype.card (GadgetVert X k m) : ℝ) ≤ (3 / 2 + η) * ((2 * k * m : ℕ) : ℝ) := by
    have h1 : (Fintype.card (GadgetVert X k m) : ℝ) =
        (Fintype.card X : ℝ) + ((k : ℝ) * (2 * (m : ℝ)) + (k : ℝ) * (m : ℝ)) := by
      simp [GadgetVert]
    push_cast at hX_card ⊢; linarith
  have hstep : (1 / (2 + η)) * ((2 * k * m : ℕ) : ℝ) ≤ ((gadgetGraph k m I).degree v : ℝ) := by
    rcases v with x | ⟨y | z⟩
    · let S := Finset.univ (α := Fin k) ×ˢ (Finset.univ (α := Fin 2) ×ˢ
        Finset.univ.filter (fun r : Fin m ↦ x ∈ I r))
      have hdeg : k * (2 * (Finset.univ.filter (fun r : Fin m ↦ x ∈ I r)).card) ≤
          (gadgetGraph k m I).degree (Sum.inl x) := by
        calc k * (2 * (Finset.univ.filter (fun r : Fin m ↦ x ∈ I r)).card)
          _ = S.card := by simp [S, Finset.card_product]
          _ ≤ ((gadgetGraph k m I).neighborFinset (Sum.inl x)).card :=
            Finset.card_le_card_of_injOn (fun p ↦ Sum.inr (Sum.inl p))
              (fun p hp ↦ by
                rw [Finset.mem_coe] at hp
                simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
                  true_and] at hp
                exact (mem_neighborFinset _ _ _).mpr hp)
              (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
      have hdegR : (2 * (k : ℝ)) * ((Finset.univ.filter (fun r : Fin m ↦ x ∈ I r)).card : ℝ) ≤
          ((gadgetGraph k m I).degree (Sum.inl x) : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hdeg; push_cast at this ⊢; linarith
      have hcov_x := hcov x; rw [ncard_mem_finset_eq] at hcov_x
      have hcov' := mul_le_mul_of_nonneg_left hcov_x (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      push_cast; linarith
    · have hdeg : k * m ≤ (gadgetGraph k m I).degree (Sum.inr (Sum.inl y)) := by
        calc k * m = (Finset.univ : Finset (Fin (k * m))).card := by simp
          _ ≤ ((gadgetGraph k m I).neighborFinset (Sum.inr (Sum.inl y))).card :=
            Finset.card_le_card_of_injOn (fun z ↦ Sum.inr (Sum.inr z))
              (fun _ _ ↦ (mem_neighborFinset _ _ _).mpr trivial)
              (fun _ _ _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
      have hdegR : (k : ℝ) * (m : ℝ) ≤ ((gadgetGraph k m I).degree (Sum.inr (Sum.inl y)) : ℝ) := by
        exact_mod_cast hdeg
      have hfrac : 1 / (2 + η) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) * (m : ℝ) by positivity]
    · have hdeg : k * (2 * m) ≤ (gadgetGraph k m I).degree (Sum.inr (Sum.inr z)) := by
        calc k * (2 * m) = (Finset.univ : Finset (Fin k × Fin 2 × Fin m)).card := by simp
          _ ≤ ((gadgetGraph k m I).neighborFinset (Sum.inr (Sum.inr z))).card :=
            Finset.card_le_card_of_injOn (fun y ↦ Sum.inr (Sum.inl y))
              (fun _ _ ↦ (mem_neighborFinset _ _ _).mpr trivial)
              (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
      have hdegR : ((2 * k * m : ℕ) : ℝ) ≤
          ((gadgetGraph k m I).degree (Sum.inr (Sum.inr z)) : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hdeg; push_cast at this ⊢; linarith
      have hfrac : 1 / (2 + η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [show (0 : ℝ) ≤ ((2 * k * m : ℕ) : ℝ) by positivity]
  have hpos1 : 0 < 1 / (2 + η) := by positivity
  have hpos2 : 0 < 3 / 2 + η := by linarith
  have hchain : ((1 / (2 + η)) * (1 / (3 / 2 + η))) * (Fintype.card (GadgetVert X k m) : ℝ) ≤
      (1 / (2 + η)) * ((2 * k * m : ℕ) : ℝ) := by
    calc ((1 / (2 + η)) * (1 / (3 / 2 + η))) * (Fintype.card (GadgetVert X k m) : ℝ)
      _ = (1 / (2 + η)) * ((1 / (3 / 2 + η)) * (Fintype.card (GadgetVert X k m) : ℝ)) := by ring
      _ ≤ (1 / (2 + η)) * ((2 * k * m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          ((one_div_mul_eq_div (3 / 2 + η) (Fintype.card (GadgetVert X k m) : ℝ)).symm ▸
            (div_le_iff₀' hpos2).mpr hcardG) hpos1.le
  exact (mul_le_mul_of_nonneg_right hηζ (Nat.cast_nonneg _)).trans (hchain.trans hstep)

private abbrev TemplateBlowupVert (W X : Type*) (k m : ℕ) : Type _ := W × GadgetVert X k m

private def templateBlowupGraph {W X : Type*} (H : SimpleGraph W) (B : SimpleGraph X)
    (k m : ℕ) (I : Fin m → Finset X) : SimpleGraph (TemplateBlowupVert W X k m) where
  Adj u v :=
    (u.1 = v.1 ∧ (gadgetGraph k m I).Adj u.2 v.2) ∨
    (H.Adj u.1 v.1 ∧ ∃ (x₁ x₂ : X), u.2 = Sum.inl x₁ ∧ v.2 = Sum.inl x₂ ∧ B.Adj x₁ x₂)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hh, hg⟩ | ⟨hh, x₁, x₂, hu, hv, hb⟩
    · exact Or.inl ⟨hh.symm, hg.symm⟩
    · exact Or.inr ⟨hh.symm, x₂, x₁, hv, hu, hb.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hg⟩ | ⟨hh, _⟩
    · exact (gadgetGraph k m I).irrefl hg
    · exact H.irrefl hh⟩

private lemma templateBlowupGraph_inl_adj {W X : Type*} {H : SimpleGraph W} {B : SimpleGraph X}
    {k m : ℕ} {I : Fin m → Finset X} {h₁ h₂ : W} {x₁ x₂ : X}
    (hadj : (templateBlowupGraph H B k m I).Adj (h₁, Sum.inl x₁) (h₂, Sum.inl x₂)) :
    B.Adj x₁ x₂ := by
  rcases hadj with ⟨_, hg⟩ | ⟨_, a₁, a₂, ha₁, ha₂, hb⟩
  · simp [gadgetGraph] at hg
  · cases ha₁; cases ha₂; exact hb

private abbrev ShadowPlusVert (W : Type*) : Type _ := W ⊕ (W ⊕ W)

private def shadowPlusGraph {W : Type*} (H : SimpleGraph W) :
    SimpleGraph (ShadowPlusVert W) where
  Adj u v := match u, v with
    | Sum.inl h₁, Sum.inl h₂ => H.Adj h₁ h₂
    | Sum.inl h₁, Sum.inr (Sum.inl h₂) => h₁ = h₂
    | Sum.inr (Sum.inl h₁), Sum.inl h₂ => h₁ = h₂
    | Sum.inr (Sum.inl h₁), Sum.inr (Sum.inr h₂) => h₁ = h₂
    | Sum.inr (Sum.inr h₁), Sum.inr (Sum.inl h₂) => h₁ = h₂
    | _, _ => False
  symm := ⟨fun u v ↦ by
    rcases u with h₁ | ⟨h₁ | h₁⟩ <;> rcases v with h₂ | ⟨h₂ | h₂⟩ <;>
      simp [H.adj_comm, eq_comm]⟩
  loopless := ⟨fun u ↦ by rcases u with h | ⟨h | h⟩ <;> simp⟩

private def templateToShadowPlusHom {W X : Type*} (H : SimpleGraph W) (B : SimpleGraph X)
    (k m : ℕ) (I : Fin m → Finset X) :
    templateBlowupGraph H B k m I →g shadowPlusGraph H where
  toFun u := match u.2 with
    | Sum.inl _ => Sum.inl u.1
    | Sum.inr (Sum.inl _) => Sum.inr (Sum.inl u.1)
    | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr u.1)
  map_rel' := by
    intro ⟨h₁, v₁⟩ ⟨h₂, v₂⟩ hadj
    rcases hadj with ⟨hh, hg⟩ | ⟨hh, x₁, x₂, hv₁, hv₂, _⟩
    · subst hh; rcases v₁ with x₁ | ⟨y₁ | z₁⟩ <;> rcases v₂ with x₂ | ⟨y₂ | z₂⟩ <;>
        simp [gadgetGraph, shadowPlusGraph] at hg ⊢
    · dsimp only at hv₁ hv₂ hh; simp [hv₁, hv₂, shadowPlusGraph, hh]

private lemma walk_getElem_support {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) (k : ℕ) (hk : k < w.support.length),
      w.support[k] = w.getVert k
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ q, k + 1, hk => by
    simp only [Walk.support_cons, List.length_cons] at hk; exact walk_getElem_support q k (by omega)

private lemma isCycle_getVert_ne_of_lt {α : Type*} {G : SimpleGraph α} {u : α}
    {c : G.Walk u u} (hc : c.IsCycle) {p q : ℕ} (hpq : p < q) (hqm : q < c.length) :
    c.getVert p ≠ c.getVert q := by
  intro heq; set m := c.length
  have hlen_tail : c.support.tail.length = m := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have hget_tail : ∀ r : ℕ, (hr : r < m) →
      c.support.tail[r]'(by omega) = c.getVert (r + 1) := fun r hr ↦ by
    rw [List.getElem_tail, walk_getElem_support]
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have h1 : c.support.tail[q - 1]'(by omega) = c.getVert q := by
      rw [hget_tail (q - 1) (by omega), Nat.sub_add_cancel (by omega)]
    have h2 : c.support.tail[m - 1]'(by omega) = c.getVert 0 := by
      rw [hget_tail (m - 1) (by omega), Nat.sub_add_cancel (by omega),
        Walk.getVert_length, Walk.getVert_zero]
    have hidx_eq : q - 1 = m - 1 :=
      hc.support_nodup.getElem_inj_iff.mp (h1.trans (heq.symm.trans h2.symm)); omega
  · have h1 : c.support.tail[p - 1]'(by omega) = c.getVert p := by
      rw [hget_tail (p - 1) (by omega), Nat.sub_add_cancel (by omega)]
    have h2 : c.support.tail[q - 1]'(by omega) = c.getVert q := by
      rw [hget_tail (q - 1) (by omega), Nat.sub_add_cancel (by omega)]
    have hidx_eq : p - 1 = q - 1 :=
      hc.support_nodup.getElem_inj_iff.mp (h1.trans (heq.trans h2.symm)); omega

private lemma exists_two_nbrs_of_isCycle {α : Type*} {G : SimpleGraph α} {u : α}
    {c : G.Walk u u} (hc : c.IsCycle) {v : α} (hv : v ∈ c.support) :
    ∃ a b : α, a ∈ c.support ∧ b ∈ c.support ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  set m := c.length; have hm3 : 3 ≤ m := hc.three_le_length
  have hex_idx : ∃ k < m, c.getVert k = v := by
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv
    rw [Walk.length_support] at hk_lt; rw [walk_getElem_support] at hk_eq
    by_cases hkm : k = m
    · subst hkm
      exact ⟨0, by omega, by rw [Walk.getVert_zero, ← Walk.getVert_length c]; exact hk_eq⟩
    · exact ⟨k, by omega, hk_eq⟩
  obtain ⟨k, hkm, rfl⟩ := hex_idx
  let kp : ℕ := if k = 0 then m - 1 else k - 1; let kn : ℕ := if k + 1 = m then 0 else k + 1
  have hkp_lt : kp < m := by dsimp only [kp]; split_ifs <;> omega
  have hkn_lt : kn < m := by dsimp only [kn]; split_ifs <;> omega
  have hkp_ne_kn : kp ≠ kn := by dsimp only [kp, kn]; split_ifs <;> omega
  have h0_eq : c.getVert 0 = c.getVert m := by simp [m]
  have hadj_n : G.Adj (c.getVert k) (c.getVert kn) := by
    by_cases hlast : k + 1 = m
    · have hkn0 : kn = 0 := by simp [kn, hlast]
      rw [hkn0, h0_eq, ← hlast]; exact c.adj_getVert_succ (by omega)
    · have hkn1 : kn = k + 1 := by simp [kn, hlast]
      rw [hkn1]; exact c.adj_getVert_succ (by omega)
  have hadj_p : G.Adj (c.getVert k) (c.getVert kp) := by
    by_cases h0 : k = 0
    · have hkp1 : kp = m - 1 := by simp [kp, h0]
      rw [h0, h0_eq, hkp1]; have h1 : m - 1 + 1 = m := by omega
      nth_rw 1 [← h1]; exact (c.adj_getVert_succ (by omega)).symm
    · have hkp1 : kp = k - 1 := by simp [kp, h0]
      rw [hkp1]; have hk1 : k - 1 + 1 = k := by omega
      nth_rw 1 [← hk1]; exact (c.adj_getVert_succ (by omega)).symm
  have hne_vert : c.getVert kp ≠ c.getVert kn := by
    rcases lt_or_gt_of_ne hkp_ne_kn with hlt | hgt
    · exact isCycle_getVert_ne_of_lt hc hlt hkn_lt
    · exact (isCycle_getVert_ne_of_lt hc hgt hkp_lt).symm
  exact ⟨c.getVert kp, c.getVert kn, Walk.getVert_mem_support c kp,
    Walk.getVert_mem_support c kn, hne_vert, hadj_p, hadj_n⟩

private lemma shadowPlusGraph_isCycle_subset_inl {W : Type*} {H : SimpleGraph W}
    {u : ShadowPlusVert W} {c : (shadowPlusGraph H).Walk u u} (hc : c.IsCycle)
    {z : ShadowPlusVert W} (hz : z ∈ c.support) : ∃ h : W, z = Sum.inl h := by
  have hno_leaf : ∀ h : W, (Sum.inr (Sum.inr h) : ShadowPlusVert W) ∉ c.support := by
    intro h hmem; obtain ⟨a, b, _, _, hab, ha, hb⟩ := exists_two_nbrs_of_isCycle hc hmem
    rcases a with ha' | ⟨ha' | ha'⟩ <;> simp only [shadowPlusGraph] at ha
    rcases b with hb' | ⟨hb' | hb'⟩ <;> simp only [shadowPlusGraph] at hb
    exact hab (by rw [← ha, ← hb])
  rcases z with h | ⟨h | h⟩
  · exact ⟨h, rfl⟩
  · exfalso; obtain ⟨a, b, ha_mem, hb_mem, hab, ha, hb⟩ := exists_two_nbrs_of_isCycle hc hz
    rcases a with ha' | ⟨ha' | ha'⟩ <;> simp only [shadowPlusGraph] at ha
    · rcases b with hb' | ⟨hb' | hb'⟩ <;> simp only [shadowPlusGraph] at hb
      · exact hab (by rw [← ha, ← hb])
      · exact hno_leaf hb' hb_mem
    · exact hno_leaf ha' ha_mem
  · exact False.elim (hno_leaf h hz)

private def shadowPlusProj {W : Type*} : ShadowPlusVert W → W
  | Sum.inl h => h
  | Sum.inr (Sum.inl h) => h
  | Sum.inr (Sum.inr h) => h

private lemma exists_proj_walk_shadowPlus {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : ShadowPlusVert W} (w : (shadowPlusGraph H).Walk u v),
      (∀ z ∈ w.support, ∃ h : W, z = Sum.inl h) →
      ∃ wH : H.Walk (shadowPlusProj u) (shadowPlusProj v),
        wH.length = w.length ∧ wH.support = w.support.map shadowPlusProj
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | u, _, @Walk.cons _ _ _ y _ hadj q, hall => by
    have hq : ∀ z ∈ q.support, ∃ h : W, z = Sum.inl h :=
      fun z hz ↦ hall z (List.mem_cons_of_mem u hz)
    obtain ⟨qH, hqlen, hqsupp⟩ := exists_proj_walk_shadowPlus q hq
    obtain ⟨hu, hhu⟩ := hall u (Walk.start_mem_support _)
    obtain ⟨hy, hhy⟩ := hall y (List.mem_cons_of_mem u (Walk.start_mem_support q))
    have hadjH : H.Adj (shadowPlusProj u) (shadowPlusProj y) := by
      rw [hhu, hhy] at hadj ⊢; exact hadj
    exact ⟨Walk.cons hadjH qH, by simp [hqlen], by simp [hqsupp]⟩

private lemma isCycle_of_odd_nodup_tail {α : Type*} {G : SimpleGraph α} {u : α}
    {w : G.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]; refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr (by decide) hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h; exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup; rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b), ¬ p.support.Nodup →
      ∃ (u : α) (q₁ : G.Walk a u) (q₂ : G.Walk u u) (q₃ : G.Walk u b),
        0 < q₂.length ∧ p = q₁.append (q₂.append q₃)
  | _, _, .nil, hpnot => by simp at hpnot
  | a, _, @Walk.cons _ _ _ y _ h r, hpnot => by
    classical
    rw [Walk.support_cons, List.nodup_cons] at hpnot
    by_cases har : a ∈ r.support
    · exact ⟨a, .nil, .cons h (r.takeUntil a har), r.dropUntil a har, by simp, by simp⟩
    · obtain ⟨u, r₁, r₂, r₃, hr₂, rfl⟩ :=
        exists_closed_subwalk_of_not_nodup r (fun hr ↦ hpnot ⟨har, hr⟩)
      exact ⟨u, .cons h r₁, r₂, r₃, hr₂, by simp⟩

private lemma shadowPlusGraph_oddGirth_le_of_isCycle {W : Type*} {H : SimpleGraph W}
    {u : ShadowPlusVert W} {c : (shadowPlusGraph H).Walk u u} (hc : c.IsCycle)
    (hodd : Odd c.length) : H.oddGirth ≤ c.length := by
  have hall : ∀ z ∈ c.support, ∃ h : W, z = Sum.inl h :=
    fun _ hz ↦ shadowPlusGraph_isCycle_subset_inl hc hz
  obtain ⟨cH, hclen, hcsupp⟩ := exists_proj_walk_shadowPlus c hall
  have hnodup : cH.support.tail.Nodup := by
    have htail : cH.support.tail = c.support.tail.map shadowPlusProj := by
      rw [hcsupp]; cases c.support <;> rfl
    rw [htail]; refine hc.support_nodup.map_on ?_
    intro z₁ hz₁ z₂ hz₂ hproj
    obtain ⟨h₁, rfl⟩ := hall z₁ (List.mem_of_mem_tail hz₁)
    obtain ⟨h₂, rfl⟩ := hall z₂ (List.mem_of_mem_tail hz₂)
    simp only [shadowPlusProj] at hproj; rw [hproj]
  have hcH_cycle : cH.IsCycle := isCycle_of_odd_nodup_tail (hclen.symm ▸ hodd) hnodup
  rw [← hclen]; exact hcH_cycle.oddGirth_le_length (hclen.symm ▸ hodd)

private lemma shadowPlusGraph_odd_walk_length_ge {W : Type*} {H : SimpleGraph W}
    {u : ShadowPlusVert W} (w : (shadowPlusGraph H).Walk u u) (hodd : Odd w.length) :
    H.oddGirth ≤ w.length ∧
      (w.length = H.oddGirth → ∀ z ∈ w.support, ∃ h : W, z = Sum.inl h) := by
  obtain ⟨v, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le hodd
  have hge : H.oddGirth ≤ w.length := (shadowPlusGraph_oddGirth_le_of_isCycle hc hcodd).trans hcle
  refine ⟨hge, fun hlen z hz ↦ ?_⟩
  by_cases hnodup : w.support.tail.Nodup
  · exact shadowPlusGraph_isCycle_subset_inl (isCycle_of_odd_nodup_tail hodd hnodup) hz
  · exfalso; cases w with
    | nil => simp at hodd
    | @cons _ y _ h₁ q =>
      have hqnot : ¬ q.support.Nodup := by simpa using hnodup
      obtain ⟨z₀, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup q hqnot
      let w₁ : (shadowPlusGraph H).Walk u u := Walk.cons h₁ (q₁.append q₃)
      have hw₁pos : 0 < w₁.length := by simp [w₁]
      have hsum : w₁.length + q₂.length = H.oddGirth := by
        have hlen' : (Walk.cons h₁ (q₁.append (q₂.append q₃))).length = H.oddGirth := hlen
        simp only [w₁, Walk.length_cons, Walk.length_append] at hlen' ⊢; omega
      have hodd_or : Odd w₁.length ∨ Odd q₂.length := by
        by_contra! hneven
        have heven_all : Even (w₁.length + q₂.length) := hneven.1.add hneven.2
        rw [hsum] at heven_all; exact (Nat.not_even_iff_odd.mpr (hlen ▸ hodd)) heven_all
      rcases hodd_or with hodd1 | hodd2
      · obtain ⟨_, c₁, hc₁, hcodd₁, hcle₁, _⟩ := w₁.exists_isCycle_odd_length_le hodd1
        have hle := (shadowPlusGraph_oddGirth_le_of_isCycle hc₁ hcodd₁).trans hcle₁
        exact not_lt_of_ge hle (by omega)
      · obtain ⟨_, c₂, hc₂, hcodd₂, hcle₂, _⟩ := q₂.exists_isCycle_odd_length_le hodd2
        have hle := (shadowPlusGraph_oddGirth_le_of_isCycle hc₂ hcodd₂).trans hcle₂
        exact not_lt_of_ge hle (by omega)

private lemma xWalk_even_dist_le {d k m : ℕ} {ι : ℝ} (hι : 0 < ι)
    {W : Type*} {H : SimpleGraph W} {X : Finset (AntipodalSphere (d + 1))}
    {I : Fin m → Finset X} :
    ∀ (s : ℕ) {h₁ h₂ : W} {x₁ x₂ : X}
      (w : (templateBlowupGraph H ((borsukGraph d ι).induce (X : Set _)) k m I).Walk
        (h₁, Sum.inl x₁) (h₂, Sum.inl x₂)),
      w.length = 2 * s → (∀ z ∈ w.support, ∃ x : X, z.2 = Sum.inl x) →
      sphereAngularDist x₁.1 x₂.1 ≤ ((2 * s : ℕ) : ℝ) * ι
  | 0, _, _, x₁, _, .nil, _, _ => by
    rw [sphereAngularDist, InnerProductGeometry.angle_self (antipodalSphere_ne_zero x₁.1)]; simp
  | 0, _, _, _, _, .cons _ _, hwlen, _ => by simp at hwlen
  | s + 1, _, _, x₁, x₂, w, hwlen, hall => by
    cases w with
    | nil => simp at hwlen
    | @cons _ z₁ _ hadj₁ q₁ =>
      cases q₁ with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hwlen; omega
      | @cons _ z₂ _ hadj₂ q₂ =>
        obtain ⟨y, hy⟩ := hall z₁ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        obtain ⟨x', hx'⟩ := hall z₂
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Walk.start_mem_support q₂)))
        rcases z₁ with ⟨h', v₁⟩; rcases z₂ with ⟨h'', v₂⟩; dsimp only at hy hx'; subst hy hx'
        have hadjB₁ := templateBlowupGraph_inl_adj hadj₁
        have hadjB₂ := templateBlowupGraph_inl_adj hadj₂
        have hq₂ : ∀ z ∈ q₂.support, ∃ x : X, z.2 = Sum.inl x :=
          fun z hz ↦ hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        have hq₂len : q₂.length = 2 * s := by simp only [Walk.length_cons] at hwlen; omega
        have hih := xWalk_even_dist_le hι s q₂ hq₂len hq₂
        let negY := (Multiplicative.ofAdd (1 : ZMod 2)) • y.1
        have hge1 : Real.pi - ι ≤ sphereAngularDist x₁.1 y.1 := hadjB₁.2
        have hge2 : Real.pi - ι ≤ sphereAngularDist y.1 x'.1 := hadjB₂.2
        have hdist1 : sphereAngularDist x₁.1 negY ≤ ι := by
          rw [sphereAngularDist_eq_sphericalDist, toSpherePt_antipodal,
            Metric.sphericalDist_neg_right, ← sphereAngularDist_eq_sphericalDist]; linarith
        have hdist2 : sphereAngularDist negY x'.1 ≤ ι := by
          rw [sphereAngularDist_eq_sphericalDist, toSpherePt_antipodal,
            Metric.sphericalDist_neg_left, ← sphereAngularDist_eq_sphericalDist]; linarith
        have htri1 : sphereAngularDist x₁.1 x'.1 ≤
            sphereAngularDist x₁.1 negY + sphereAngularDist negY x'.1 :=
          InnerProductGeometry.angle_le_angle_add_angle x₁.1.1 negY.1 x'.1.1
        have htri2 : sphereAngularDist x₁.1 x₂.1 ≤
            sphereAngularDist x₁.1 x'.1 + sphereAngularDist x'.1 x₂.1 :=
          InnerProductGeometry.angle_le_angle_add_angle x₁.1.1 x'.1.1 x₂.1.1
        push_cast at hih ⊢; linarith

private lemma xWalk_odd_dist_ge {d k m : ℕ} {ι : ℝ} (hι : 0 < ι)
    {W : Type*} {H : SimpleGraph W} {X : Finset (AntipodalSphere (d + 1))}
    {I : Fin m → Finset X} {s : ℕ} {h₁ h₂ : W} {x₁ x₂ : X}
    (w : (templateBlowupGraph H ((borsukGraph d ι).induce (X : Set _)) k m I).Walk
      (h₁, Sum.inl x₁) (h₂, Sum.inl x₂)) (hwlen : w.length = 2 * s + 1)
    (hall : ∀ z ∈ w.support, ∃ x : X, z.2 = Sum.inl x) :
    Real.pi - ((2 * s + 1 : ℕ) : ℝ) * ι ≤ sphereAngularDist x₁.1 x₂.1 := by
  cases w with
  | nil => simp at hwlen
  | @cons _ z₁ _ hadj₁ q =>
    obtain ⟨y, hy⟩ := hall z₁ (List.mem_cons_of_mem _ (Walk.start_mem_support q))
    rcases z₁ with ⟨h', v₁⟩; dsimp only at hy; subst hy
    have hadjB₁ := templateBlowupGraph_inl_adj hadj₁
    have hq : ∀ z ∈ q.support, ∃ x : X, z.2 = Sum.inl x :=
      fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)
    have hqlen : q.length = 2 * s := by simp only [Walk.length_cons] at hwlen; omega
    have heven := xWalk_even_dist_le hι s q hqlen hq
    let negX₁ := (Multiplicative.ofAdd (1 : ZMod 2)) • x₁.1
    have hge1 : Real.pi - ι ≤ sphereAngularDist x₁.1 y.1 := hadjB₁.2
    have hdist1 : sphereAngularDist negX₁ y.1 ≤ ι := by
      rw [sphereAngularDist_eq_sphericalDist, toSpherePt_antipodal,
        Metric.sphericalDist_neg_left, ← sphereAngularDist_eq_sphericalDist]; linarith
    have htri : sphereAngularDist negX₁ x₂.1 ≤
        sphereAngularDist negX₁ y.1 + sphereAngularDist y.1 x₂.1 :=
      InnerProductGeometry.angle_le_angle_add_angle negX₁.1 y.1.1 x₂.1.1
    have hneg_eq : sphereAngularDist negX₁ x₂.1 = Real.pi - sphereAngularDist x₁.1 x₂.1 := by
      rw [sphereAngularDist_eq_sphericalDist, toSpherePt_antipodal,
        Metric.sphericalDist_neg_left, ← sphereAngularDist_eq_sphericalDist]
    push_cast at heven ⊢; linarith

private lemma walk_getVert_append_left {α : Type*} {G : SimpleGraph α} :
    ∀ {u v w : α} (p₁ : G.Walk u v) (p₂ : G.Walk v w) (j : ℕ),
      j ≤ p₁.length → (p₁.append p₂).getVert j = p₁.getVert j
  | _, _, _, .nil, _, 0, _ => by simp
  | _, _, _, .nil, _, j + 1, hj => by simp at hj
  | _, _, _, .cons _ _, _, 0, _ => rfl
  | _, _, _, .cons hadj q, p₂, j + 1, hj => by
    simp only [Walk.cons_append, Walk.getVert_cons_succ]
    exact walk_getVert_append_left q p₂ j (by simp only [Walk.length_cons] at hj; omega)

private lemma odd_walk_length_ge_in_templateBlowup {d k m : ℕ} {θ ι : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hι : 0 < ι)
    {W : Type*} (H : SimpleGraph W) (hH : ¬ H.IsBipartite)
    (hι_bound : ((H.oddGirth + 2 : ℕ) : ℝ) * ι < θ)
    {X : Finset (AntipodalSphere (d + 1))} {I : Fin m → Finset X}
    (hindep : ∀ r : Fin m, ((borsukGraph d θ).induce (X : Set _)).IsIndepSet (I r : Set X)) :
    ((H.oddGirth + 4 : ℕ) : ℕ∞) ≤
      (templateBlowupGraph H ((borsukGraph d ι).induce (X : Set _)) k m I).eoddGirth := by
  classical
  let B := (borsukGraph d ι).induce (X : Set (AntipodalSphere (d + 1)))
  let H0 := templateBlowupGraph H B k m I
  have hH_odd : Odd H.oddGirth := odd_oddGirth hH
  have hH_ge3 : 3 ≤ H.oddGirth := three_le_oddGirth hH
  rw [le_eoddGirth]; intro a w _ hodd; by_contra hlt; rw [ENat.natCast_le_natCast, not_le] at hlt
  have hw_le : w.length ≤ H.oddGirth + 2 := by
    obtain ⟨r₁, hr₁⟩ := hH_odd; obtain ⟨r₂, hr₂⟩ := hodd; omega
  have hex_exact : ∃ w' : H0.Walk a a, w'.length = H.oddGirth + 2 := by
    obtain ⟨r₁, hr₁⟩ := hH_odd; obtain ⟨r₂, hr₂⟩ := hodd
    cases w with
    | nil => simp at hr₂
    | @cons _ b _ hadj q =>
      have hbounce : ∀ s : ℕ, ∃ p : H0.Walk a a, p.length = (Walk.cons hadj q).length + 2 * s := by
        intro s; induction s with
        | zero => exact ⟨Walk.cons hadj q, by simp⟩
        | succ s ih =>
          obtain ⟨p, hp⟩ := ih; exact ⟨Walk.cons hadj (Walk.cons hadj.symm p), by simp [hp]; omega⟩
      obtain ⟨w', hw'⟩ := hbounce (r₁ + 1 - r₂); exact ⟨w', by omega⟩
  obtain ⟨w', hw'len⟩ := hex_exact
  by_cases hallX : ∀ z ∈ w'.support, ∃ x : X, z.2 = Sum.inl x
  · cases w' with
    | nil => simp at hw'len
    | @cons _ z₁ _ hadj₁ q =>
      obtain ⟨x₀, hx₀⟩ := hallX a (Walk.start_mem_support _)
      obtain ⟨x₁, hx₁⟩ := hallX z₁ (List.mem_cons_of_mem a (Walk.start_mem_support q))
      rcases a with ⟨h₀, v₀⟩; rcases z₁ with ⟨h₁, v₁⟩; dsimp only at hx₀ hx₁; subst hx₀ hx₁
      have hadjB := templateBlowupGraph_inl_adj hadj₁
      have hq_all : ∀ z ∈ q.support, ∃ x : X, z.2 = Sum.inl x :=
        fun z hz ↦ hallX z (List.mem_cons_of_mem _ hz)
      obtain ⟨r, hr⟩ := hH_odd
      have hs : q.length = 2 * (r + 1) := by simp only [Walk.length_cons] at hw'len; omega
      have heven_dist := xWalk_even_dist_le hι (r + 1) q hs hq_all
      have hcomm : sphereAngularDist x₁.1 x₀.1 = sphereAngularDist x₀.1 x₁.1 :=
        InnerProductGeometry.angle_comm x₁.1.1 x₀.1.1
      rw [hcomm] at heven_dist; have hgeB : Real.pi - ι ≤ sphereAngularDist x₀.1 x₁.1 := hadjB.2
      have hlen_eq : 2 * (r + 1) + 1 = H.oddGirth + 2 := by
        simp only [Walk.length_cons] at hw'len; omega
      have hcast : ((2 * (r + 1) : ℕ) : ℝ) + 1 = ((H.oddGirth + 2 : ℕ) : ℝ) := by
        exact_mod_cast hlen_eq
      have hmul_eq : ((2 * (r + 1) : ℕ) : ℝ) * ι + ι = ((H.oddGirth + 2 : ℕ) : ℝ) * ι := by
        calc ((2 * (r + 1) : ℕ) : ℝ) * ι + ι
          _ = (((2 * (r + 1) : ℕ) : ℝ) + 1) * ι := by ring
          _ = ((H.oddGirth + 2 : ℕ) : ℝ) * ι := by rw [hcast]
      linarith [hθ.2, hι_bound]
  · push Not at hallX; obtain ⟨z₀, hz₀_mem, hz₀_notX⟩ := hallX
    let w₀ : H0.Walk z₀ z₀ := (w'.dropUntil z₀ hz₀_mem).append (w'.takeUntil z₀ hz₀_mem)
    have hw₀_len : w₀.length = H.oddGirth + 2 := by
      have hspec : (w'.takeUntil z₀ hz₀_mem).append (w'.dropUntil z₀ hz₀_mem) = w' := by simp
      calc w₀.length
        _ = (w'.dropUntil z₀ hz₀_mem).length + (w'.takeUntil z₀ hz₀_mem).length :=
          Walk.length_append _ _
        _ = (w'.takeUntil z₀ hz₀_mem).length + (w'.dropUntil z₀ hz₀_mem).length := Nat.add_comm _ _
        _ = ((w'.takeUntil z₀ hz₀_mem).append (w'.dropUntil z₀ hz₀_mem)).length :=
          (Walk.length_append _ _).symm
        _ = w'.length := congrArg Walk.length hspec
        _ = H.oddGirth + 2 := hw'len
    let φ := templateToShadowPlusHom H B k m I
    let w₀Plus : (shadowPlusGraph H).Walk (φ z₀) (φ z₀) := w₀.map φ
    have hw₀Plus_len : w₀Plus.length = H.oddGirth + 2 := (w₀.length_map φ).trans hw₀_len
    have hz₀_not_inl : ∀ h : W, φ z₀ ≠ Sum.inl h := by
      intro h heq; rcases z₀ with ⟨hzW, x | ⟨y | z⟩⟩
      · exact hz₀_notX x rfl
      · simp [φ, templateToShadowPlusHom] at heq
      · simp [φ, templateToShadowPlusHom] at heq
    have hw₀Plus_not_nodup : ¬ w₀Plus.support.tail.Nodup := by
      intro hnodup
      have hwcycle := isCycle_of_odd_nodup_tail (hw₀Plus_len ▸ ⟨(H.oddGirth + 1) / 2, by
        obtain ⟨r, hr⟩ := hH_odd; omega⟩) hnodup
      obtain ⟨h, hh⟩ := shadowPlusGraph_isCycle_subset_inl hwcycle (Walk.start_mem_support _)
      exact hz₀_not_inl h hh
    dsimp only [w₀Plus] at hw₀Plus_not_nodup; generalize hw₀_eq : w₀ = w₀'
    rw [hw₀_eq] at hw₀_len hw₀Plus_not_nodup
    cases w₀' with
    | nil => simp at hw₀_len
    | @cons _ v₁ _ hadj_first q₀ =>
      have hq₀_len : q₀.length = H.oddGirth + 1 := by simp only [Walk.length_cons] at hw₀_len; omega
      have hq₀Plus_not_nodup : ¬ (q₀.map φ).support.Nodup := by simpa using hw₀Plus_not_nodup
      obtain ⟨u, q₁, q₂, q₃, hq₂pos, hmap_eq⟩ :=
        exists_closed_subwalk_of_not_nodup (q₀.map φ) hq₀Plus_not_nodup
      let c₁ : (shadowPlusGraph H).Walk (φ z₀) (φ z₀) :=
        Walk.cons (φ.map_rel hadj_first) (q₁.append q₃)
      have hc_sum : 1 + (q₁.length + q₃.length) + q₂.length = H.oddGirth + 2 := by
        have h1 : (q₀.map φ).length = q₁.length + (q₂.length + q₃.length) := by
          rw [hmap_eq, Walk.length_append, Walk.length_append]
        rw [Walk.length_map] at h1; omega
      have hc₁_len : c₁.length = 1 + (q₁.length + q₃.length) := by
        simp only [c₁, Walk.length_cons, Walk.length_append]; omega
      have hq₂_odd : Odd q₂.length := by
        by_contra hq₂_even; rw [Nat.not_odd_iff_even] at hq₂_even
        have hc₁_odd : Odd c₁.length := by
          obtain ⟨r₁, hr₁⟩ := hH_odd; obtain ⟨r₂, hr₂⟩ := hq₂_even
          rw [hc₁_len]; exact ⟨r₁ + 1 - r₂, by omega⟩
        obtain ⟨hc₁_ge, hc₁_inl⟩ := shadowPlusGraph_odd_walk_length_ge c₁ hc₁_odd
        have hc₁_lt : c₁.length < H.oddGirth + 2 := by omega
        have hc₁_eq : c₁.length = H.oddGirth := by
          obtain ⟨r₁, hr₁⟩ := hH_odd; obtain ⟨r₂, hr₂⟩ := hc₁_odd; omega
        obtain ⟨h, hh⟩ := hc₁_inl hc₁_eq (φ z₀) (Walk.start_mem_support c₁)
        exact hz₀_not_inl h hh
      obtain ⟨hq₂_ge, hq₂_inl⟩ := shadowPlusGraph_odd_walk_length_ge q₂ hq₂_odd
      have hq₂_lt : q₂.length < H.oddGirth + 2 := by omega
      have hq₂_eq : q₂.length = H.oddGirth := by
        obtain ⟨r₁, hr₁⟩ := hH_odd; obtain ⟨r₂, hr₂⟩ := hq₂_odd; omega
      have hq₃_pos : 0 < q₃.length := by
        cases q₃ with
        | nil =>
          obtain ⟨h, hh⟩ := hq₂_inl hq₂_eq (φ z₀) (Walk.start_mem_support q₂)
          exact False.elim (hz₀_not_inl h hh)
        | cons _ _ => simp
      have hq₁_zero : q₁.length = 0 := by omega
      have hq₂_verts : ∀ j ≤ H.oddGirth, ∃ h : W, φ (q₀.getVert j) = Sum.inl h := by
        intro j hj; have hmem_q₂ : φ (q₀.getVert j) ∈ q₂.support := by
          have hj_eq : (q₀.map φ).getVert j = q₂.getVert j := by
            rw [hmap_eq]; cases q₁ with
            | nil => simp only [Walk.nil_append]; exact walk_getVert_append_left q₂ q₃ j (by omega)
            | cons _ _ => simp at hq₁_zero
          rw [← Walk.getVert_map φ q₀ j, hj_eq]; exact Walk.getVert_mem_support q₂ (by omega)
        exact hq₂_inl hq₂_eq _ hmem_q₂
      have hstep_walk : ∀ (n : ℕ) (hn : n ≤ H.oddGirth),
          ∃ p : H0.Walk v₁ (q₀.getVert n),
            p.length = n ∧ ∀ z ∈ p.support, ∃ x : X, z.2 = Sum.inl x := by
        intro n; induction n with
        | zero =>
          intro _; obtain ⟨h, hh⟩ := hq₂_verts 0 (Nat.zero_le _)
          have hv₁X : ∃ x : X, v₁.2 = Sum.inl x := by
            rcases v₁ with ⟨hw1, x | ⟨y | z⟩⟩
            · exact ⟨x, rfl⟩
            · simp [φ, templateToShadowPlusHom] at hh
            · simp [φ, templateToShadowPlusHom] at hh
          rw [Walk.getVert_zero]; refine ⟨.nil, rfl, fun z hz ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hv₁X
        | succ n ih =>
          intro hn; obtain ⟨p, hplen, hpX⟩ := ih (by omega)
          have hadj_step : H0.Adj (q₀.getVert n) (q₀.getVert (n + 1)) :=
            q₀.adj_getVert_succ (by omega)
          obtain ⟨h, hh⟩ := hq₂_verts (n + 1) hn; let vnext := q₀.getVert (n + 1)
          have hnextX : ∃ x : X, vnext.2 = Sum.inl x := by
            have hh' : φ vnext = Sum.inl h := hh; rcases vnext with ⟨hw1, x | ⟨y | z⟩⟩
            · exact ⟨x, rfl⟩
            · simp [φ, templateToShadowPlusHom] at hh'
            · simp [φ, templateToShadowPlusHom] at hh'
          refine ⟨p.append (Walk.cons hadj_step .nil), by simp [hplen], fun z hz ↦ ?_⟩
          rw [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
            List.mem_cons, List.mem_singleton] at hz
          rcases hz with hz | rfl | rfl
          · exact hpX z hz
          · exact hpX _ (Walk.end_mem_support p)
          · exact hnextX
      obtain ⟨p_mid, hp_len, hp_X⟩ := hstep_walk H.oddGirth le_rfl
      have hadj_last : H0.Adj (q₀.getVert H.oddGirth) z₀ := by
        have h1 := q₀.adj_getVert_succ (i := H.oddGirth) (by omega)
        have h2 : q₀.getVert (H.oddGirth + 1) = z₀ := by rw [← hq₀_len, Walk.getVert_length]
        rwa [h2] at h1
      obtain ⟨x₂, hx₂⟩ := hp_X v₁ (Walk.start_mem_support p_mid)
      obtain ⟨x₀, hx₀⟩ := hp_X (q₀.getVert H.oddGirth) (Walk.end_mem_support p_mid)
      rcases hv₁ : q₀.getVert 0 with ⟨h_a, v₁'⟩; rcases hv₂ : q₀.getVert H.oddGirth with ⟨h_b, v₂'⟩
      rcases z₀ with ⟨h_z, v_z⟩; rw [Walk.getVert_zero] at hv₁
      rw [hv₁] at hx₂ hadj_first; rw [hv₂] at hx₀ hadj_last
      let p_mid' := p_mid.copy hv₁ hv₂
      dsimp only at hx₂ hx₀; subst hx₂ hx₀
      obtain ⟨a_idx, b_idx, r_idx, hv_z, hh1, hh2, hx₂I, hx₀I⟩ :
          ∃ (a_idx : Fin k) (b_idx : Fin 2) (r_idx : Fin m),
            v_z = Sum.inr (Sum.inl (a_idx, b_idx, r_idx)) ∧
            h_z = h_a ∧ h_z = h_b ∧ x₂ ∈ I r_idx ∧ x₀ ∈ I r_idx := by
        rcases hadj_first with ⟨hh1, hg1⟩ | ⟨_, _, _, h1, _⟩
        · rcases hadj_last with ⟨hh2, hg2⟩ | ⟨_, _, _, _, h2, _⟩
          · rcases v_z with x_z | ⟨⟨a_idx, b_idx, r_idx⟩ | z_idx⟩
            · exact False.elim (hz₀_notX x_z rfl)
            · exact ⟨a_idx, b_idx, r_idx, rfl, hh1, hh2.symm, hg1, hg2⟩
            · simp [gadgetGraph] at hg1
          · exact False.elim (hz₀_notX _ h2)
        · exact False.elim (hz₀_notX _ h1)
      subst hh1; have hhb : h_b = h_z := hh2.symm; subst hhb
      have hdist_le : sphereAngularDist x₂.1 x₀.1 ≤ Real.pi - θ := by
        by_cases hxeq : x₂ = x₀
        · subst hxeq
          rw [sphereAngularDist_def, InnerProductGeometry.angle_self (antipodalSphere_ne_zero x₂.1)]
          linarith [hθ.2]
        · by_contra hgt; push Not at hgt
          exact hindep r_idx hx₂I hx₀I hxeq ⟨fun h ↦ hxeq (Subtype.ext h), le_of_lt hgt⟩
      obtain ⟨s, hs⟩ := hH_odd
      have hdist_ge := xWalk_odd_dist_ge hι p_mid'
        (by simpa [p_mid'] using hp_len.trans hs) (by simpa [p_mid'] using hp_X)
      rw [← hs] at hdist_ge; push_cast at hdist_ge hι_bound ⊢; nlinarith [hι]

private lemma exists_hom_of_hom_templateBlowup {W X U : Type*} [Fintype W] [Fintype U]
    {N k m : ℕ} (hU : Fintype.card U ≤ N)
    {H : SimpleGraph W} {B : SimpleGraph X} (hB : ¬ B.Colorable (N ^ Fintype.card W))
    {I : Fin m → Finset X} {J : SimpleGraph U}
    (φ : templateBlowupGraph H B k m I →g J) : Nonempty (H →g J) := by
  classical
  let c : X → (W → U) := fun x h ↦ φ (h, Sum.inl x)
  have hnot_proper : ¬ ∀ x y : X, B.Adj x y → c x ≠ c y := by
    intro hprop; apply hB
    have hcard_le : Fintype.card (W → U) ≤ N ^ Fintype.card W := by
      rw [Fintype.card_fun]; exact Nat.pow_le_pow_left hU (Fintype.card W)
    let emb := (Fintype.equivFin (W → U)).toEmbedding.trans (Fin.castLEEmb hcard_le)
    exact ⟨⟨fun x ↦ emb (c x), fun {x y} hxy ↦ emb.injective.ne (hprop x y hxy)⟩⟩
  push Not at hnot_proper; obtain ⟨x, y, hxy, hc_eq⟩ := hnot_proper
  refine ⟨⟨fun h ↦ φ (h, Sum.inl x), fun {h h'} hhh' ↦ ?_⟩⟩
  have hmap := φ.map_rel (Or.inr ⟨hhh', x, y, rfl, rfl, hxy⟩ :
    (templateBlowupGraph H B k m I).Adj (h, Sum.inl x) (h', Sum.inl y))
  have heq : φ (h', Sum.inl y) = φ (h', Sum.inl x) := (congrFun hc_eq h').symm
  rwa [heq] at hmap

/-- **General template blow-up construction (`prop:construction`)**: for every `N ≥ 1`, `ε > 0`,
and nonbipartite finite graph `H`, there exists a finite graph `H'` on `Fin n'` with extended odd
girth at least `H.oddGirth + 4`, minimum degree at least `(1 / (3|V(H)|) - ε) n'`, such that any
homomorphism from `H'` into a graph `J` on at most `N` vertices yields a homomorphism `H →g J`. -/
theorem exists_highOddGirth_noHom_graph (N : ℕ) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : ¬ H.IsBipartite) :
    ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (_ : DecidableRel H'.Adj),
      ((H.oddGirth + 4 : ℕ) : ℕ∞) ≤ H'.eoddGirth ∧
      (1 / (3 * (Fintype.card W : ℝ)) - ε) * (n' : ℝ) ≤ (H'.minDegree : ℝ) ∧
      ∀ {U : Type*} [Fintype U] (J : SimpleGraph U),
        Fintype.card U ≤ N → Nonempty (H' →g J) → Nonempty (H →g J) := by
  classical
  have hW_pos : 0 < Fintype.card W :=
    lt_of_lt_of_le (by omega : 0 < 3) ((three_le_oddGirth hH).trans (oddGirth_le_card hH))
  have hW_posR : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hd_one : 1 ≤ N ^ Fintype.card W := Nat.one_le_pow _ _ hN
  let d : ℕ := N ^ Fintype.card W
  let ζ : ℝ := ε * (Fintype.card W : ℝ); have hζ_pos : 0 < ζ := mul_pos hε hW_posR
  let η : ℝ := min 1 (2 * ζ); have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
  have hη_le_one : η ≤ 1 := min_le_left 1 (2 * ζ); have hη_le_two_ζ : η ≤ 2 * ζ := min_le_right 1 _
  have hηζ : 1 / 3 - ζ ≤ (1 / (2 + η)) * (1 / (3 / 2 + η)) := by
    have hsq : η ^ 2 ≤ η := by nlinarith
    rw [one_div_mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨θ, hθ, hcover⟩ := exists_indepSet_cover_borsukGraph d hη_pos
  let ι : ℝ := θ / ((H.oddGirth + 3 : ℕ) : ℝ); have hι_pos : 0 < ι := div_pos hθ.1 (by positivity)
  have hι_bound : ((H.oddGirth + 2 : ℕ) : ℝ) * ι < θ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; push_cast; nlinarith [hθ.1]
  obtain ⟨X, hX_not_col⟩ :=
    exists_finset_not_colorable_borsukGraph d hι_pos d (by nlinarith [hd_one])
  obtain ⟨m, I, hm_pos, hindep, hcov⟩ := hcover X
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let k : ℕ := max 1 (Nat.ceil ((X.card : ℝ) / (2 * η * (m : ℝ))))
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hX_card : (Fintype.card X : ℝ) ≤ η * ((2 * k * m : ℕ) : ℝ) := by
    rw [Fintype.card_coe]; have hceil : (X.card : ℝ) / (2 * η * (m : ℝ)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * η * (m : ℝ))).mp hceil; push_cast; linarith
  let B := (borsukGraph d ι).induce (X : Set (AntipodalSphere (d + 1)))
  let H0 := templateBlowupGraph H B k m I; let n' : ℕ := Fintype.card (TemplateBlowupVert W X k m)
  let eW : Fin n' ≃ TemplateBlowupVert W X k m := (Fintype.equivFin _).symm
  let H' : SimpleGraph (Fin n') := H0.comap eW
  have hiso : H' ≃g H0 := { toEquiv := eW, map_rel_iff' := Iff.rfl }
  refine ⟨n', H', inferInstance, ?_, ?_, ?_⟩
  · rw [hiso.eoddGirth_eq]
    exact odd_walk_length_ge_in_templateBlowup hθ hι_pos H hH hι_bound hindep
  · have hdegG : ∀ v : GadgetVert X k m,
        (1 / 3 - ζ) * (Fintype.card (GadgetVert X k m) : ℝ) ≤ ((gadgetGraph k m I).degree v : ℝ) :=
      gadgetGraph_degree_ge hη_pos hηζ hX_card hcov
    have hdegH0 : ∀ u : TemplateBlowupVert W X k m,
        (1 / (3 * (Fintype.card W : ℝ)) - ε) * (n' : ℝ) ≤ (H0.degree u : ℝ) := by
      intro ⟨h, v⟩
      have hle_deg : (gadgetGraph k m I).degree v ≤ H0.degree (h, v) :=
        Finset.card_le_card_of_injOn (fun w ↦ (h, w))
          (fun w hw ↦ (mem_neighborFinset _ _ _).mpr
            (Or.inl ⟨rfl, (mem_neighborFinset _ _ _).mp hw⟩))
          (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)
      have hcard_prod : (n' : ℝ) =
          (Fintype.card W : ℝ) * (Fintype.card (GadgetVert X k m) : ℝ) := by simp [n']
      have halg : (1 / (3 * (Fintype.card W : ℝ)) - ε) * (n' : ℝ) =
          (1 / 3 - ζ) * (Fintype.card (GadgetVert X k m) : ℝ) := by
        rw [hcard_prod]; dsimp only [ζ]; field_simp [hW_posR.ne']
      rw [halg]; exact (hdegG v).trans (Nat.cast_le.mpr hle_deg)
    have hpos_card : 0 < n' := by
      have hG_pos : 0 < Fintype.card (GadgetVert X k m) := by simp [GadgetVert]; omega
      simp only [n', Fintype.card_prod]; exact Nat.mul_pos hW_pos hG_pos
    have hne_vert : Nonempty (Fin n') := ⟨⟨0, hpos_card⟩⟩
    obtain ⟨u₀, hu₀⟩ := H'.exists_minimal_degree_vertex
    have hmin_eq : H'.minDegree = H'.degree u₀ := hu₀
    rw [hmin_eq, (hiso.degree_eq u₀).symm]; exact hdegH0 (hiso u₀)
  · intro U _ J hU ⟨φ⟩
    exact exists_hom_of_hom_templateBlowup hU hX_not_col (φ.comp hiso.symm.toHom)

/-! ### 5. Asymmetric Homomorphism Threshold Lower Bound -/

private lemma fin_sub_eq_one_cases {n : ℕ} {i j : Fin (n + 2)} (h : i - j = 1) :
    j.val + 1 = i.val ∨ (j.val + 1 = n + 2 ∧ i.val = 0) := by
  have hval := congrArg Fin.val ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 j))
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hval
  by_cases hlast : j.val + 1 = n + 2
  · rw [hlast, Nat.mod_self] at hval; exact Or.inr ⟨hlast, hval⟩
  · rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)] at hval; exact Or.inl hval.symm

private lemma isContained_cycleGraph_of_isCycle {V : Type*} {G : SimpleGraph V} {a : V}
    {w : G.Walk a a} (hw : w.IsCycle) {m : ℕ} (hm3 : 3 ≤ m) (hlen : w.length = m) :
    cycleGraph m ⊑ G := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  let f : Fin (n + 2) → V := fun i ↦ w.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij; by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := Fin.val_ne_of_ne hne; omega
    rcases hlt_or with hlt | hgt
    · exact isCycle_getVert_ne_of_lt hw hlt (by have := j.isLt; omega) hij
    · exact isCycle_getVert_ne_of_lt hw hgt (by have := i.isLt; omega) hij.symm
  have hstep : ∀ {p q : Fin (n + 2)},
      p.val + 1 = q.val ∨ (p.val + 1 = n + 2 ∧ q.val = 0) → G.Adj (f p) (f q) := by
    intro p q hpq; rcases hpq with hsucc | ⟨hlast, hzero⟩
    · dsimp only [f]; rw [← hsucc]; exact w.adj_getVert_succ (by omega)
    · dsimp only [f]
      have h1 : G.Adj (w.getVert p.val) (w.getVert (p.val + 1)) := w.adj_getVert_succ (by omega)
      have h2 : w.getVert (p.val + 1) = w.getVert q.val := by
        rw [hlast, hzero, ← hlen, Walk.getVert_length, Walk.getVert_zero]
      rwa [h2] at h1
  have hmap : ∀ {i j : Fin (n + 2)}, (cycleGraph (n + 2)).Adj i j → G.Adj (f i) (f j) := by
    intro i j hadj; rw [cycleGraph_adj] at hadj; rcases hadj with h1 | h2
    · exact (hstep (fin_sub_eq_one_cases h1)).symm
    · exact hstep (fin_sub_eq_one_cases h2)
  exact ⟨⟨⟨f, fun h ↦ hmap h⟩, hfinj⟩⟩

private lemma eoddGirth_cycleGraph_odd {i : ℕ} (hi : 1 ≤ i) :
    (cycleGraph (2 * i + 1)).eoddGirth ≤ ((2 * i + 1 : ℕ) : ℕ∞) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * i + 1 = m + 3 := ⟨2 * i - 2, by omega⟩; rw [hm]
  have hlen : (cycleGraph.cycle m).length = m + 3 := cycleGraph.length_cycle
  simpa [hlen] using cycleGraph.isCycle_cycle.eoddGirth_le_length ⟨i, by omega⟩

/-- **Lower bound on the asymmetric homomorphism threshold (`proof:lowerbound`)**: for every
$k \ge 2$ and $t \ge 3$,
$\delta_{\hom}(\{C_3, \dots, C_{2k+1}\}, \{C_3, \dots, C_{2k-3}, \Gamma_{k-2}^t\}) \ge
1 / (3|V(\Gamma_{k-2}^t)|)$. -/
theorem le_asymHomThreshold_iteratedGenMycielski (k t : ℕ) (hk : 2 ≤ k) (ht : 3 ≤ t) :
    1 / (3 * (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ)) ≤
      asymHomThreshold (oddCycleFamily (2 * k + 1))
        (insert (toFinPattern (iteratedGenMycielski (k - 2) t))
          (oddCycleFamily (2 * k - 3))) := by
  let Γ := iteratedGenMycielski (k - 2) t; let W := IteratedGenMycielskiVert (k - 2) t
  let ℱ₁ := oddCycleFamily (2 * k + 1)
  let ℱ₂ := insert (toFinPattern Γ) (oddCycleFamily (2 * k - 3))
  have hΓ_eodd : Γ.eoddGirth = ((2 * (k - 2) + 3 : ℕ) : ℕ∞) :=
    eoddGirth_iteratedGenMycielski (k - 2) t ht
  have hΓ_nb : ¬ Γ.IsBipartite :=
    eoddGirth_ne_top.mp (by rw [hΓ_eodd]; exact ENat.natCast_ne_top _)
  have hΓ_odd : Γ.oddGirth = 2 * (k - 2) + 3 := oddGirth_iteratedGenMycielski (k - 2) t ht
  have hW_pos : 0 < Fintype.card W :=
    lt_of_lt_of_le (by omega : 0 < 3) ((three_le_oddGirth hΓ_nb).trans (oddGirth_le_card hΓ_nb))
  have hnonempty : ∀ p ∈ ℱ₂, 0 < p.1 := by
    intro p hp; rcases Set.mem_insert_iff.mp hp with rfl | hcycle
    · exact hW_pos
    · obtain ⟨i, _, _, rfl⟩ := hcycle; dsimp only; omega
  refine le_asymHomThreshold_of_forall_lt hnonempty ?_
  intro c _ hclt hupper; obtain ⟨N, J, hJfree, hmap⟩ := hupper
  let ε : ℝ := 1 / (3 * (Fintype.card W : ℝ)) - c; have hε : 0 < ε := sub_pos.mpr hclt
  obtain ⟨n', H', _, hH'_girth, hH'_deg, hH'_nohom⟩ :=
    exists_highOddGirth_noHom_graph (max N 1) (le_max_of_le_right le_rfl) hε Γ hΓ_nb
  rw [show ((Γ.oddGirth + 4 : ℕ) : ℕ∞) = ((2 * k + 3 : ℕ) : ℕ∞) by
    rw [hΓ_odd]; congr 1; omega] at hH'_girth
  have hH'_free : FamilyFree ℱ₁ H' := by
    intro p hp hsub; obtain ⟨i, hi1, hik, rfl⟩ := hp
    have hle := ENat.natCast_le_natCast.mp
      (hH'_girth.trans (hsub.eoddGirth_le.trans (eoddGirth_cycleGraph_odd hi1)))
    omega
  have hdeg_c : c * (n' : ℝ) ≤ (H'.minDegree : ℝ) := by
    rwa [show 1 / (3 * (Fintype.card W : ℝ)) - ε = c by dsimp only [ε]; ring] at hH'_deg
  obtain ⟨φ⟩ := hH'_nohom J (by simp) (hmap n' H' hH'_free hdeg_c)
  have hJ_eodd : ((2 * (k - 2) + 3 : ℕ) : ℕ∞) ≤ J.eoddGirth := by
    rw [le_eoddGirth]; intro a w hw hodd; obtain ⟨i, hi⟩ := hodd
    have h3 : 3 ≤ w.length := hw.three_le_length; have hi1 : 1 ≤ i := by omega
    by_cases hik : 2 * i + 1 ≤ 2 * k - 3
    · exfalso; exact hJfree _ (Set.mem_insert_of_mem _ ⟨i, hi1, hik, rfl⟩)
        (isContained_cycleGraph_of_isCycle hw (by omega) hi)
    · exact ENat.natCast_le_natCast.mpr (by omega)
  have hind : Γ ⊴ J := isIndContained_of_hom_iteratedGenMycielski (k - 2) t ht hJ_eodd φ
  exact hJfree _ (Set.mem_insert _ _) ((isoToFinPattern Γ).isContained.trans hind.isContained)

end Papers.arxiv_2609_25390
