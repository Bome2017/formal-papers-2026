module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.Setup
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Walk
import Mathlib.Tactic.Zify

/-!
# Armed Rooted Multigraphs, Depth Bounds, and Ambient Invariant (`arXiv:2610.09648`)

Rooted multigraph carrier, numerical depth and arm-length bounds, root-path classification,
root-preserving walk shortening, and the ambient exit-completeness invariant for Section 3 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.boundC`, `boundI`, `boundW`, `boundA`, `boundF`: depth/arm bounds.
* `Papers.arxiv_2610_09648.mkGraphOfEnds`, `shortenKeepLast`, `shortenKeepFirst`: multigraph
  constructor and root-preserving directed walk shortening.
* `Papers.arxiv_2610_09648.ArmedRootedGraph`: loopless connected bridgeless finite multigraph
  carrier on `Graph (α ⊕ ℕ) (β ⊕ ℕ)` with geodesic degree-two arm pairs and root-path
  classifications (`isPath_from_root_cases`, `isPath_to_root_cases`).
* `Papers.arxiv_2610_09648.IsAmbientAux`: ambient exit-completeness invariant and real-walk
  translation (`toRealWalk`, `toRealWalk_followsOrientation_of_agree`).

## Source correspondence

* `new.tex`, Section 3 (`\label{sec:rooted-orientations}`,
  lines 157 and 179–194, and `\label{lem:ambient-savings}` ambient exit requirement, line 268).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2

section ArithmeticBounds
/-- General ordinary root-path length bound `C_R(z) = z(2R + 1 - z)`. -/
@[expose] def boundC (R z : ℕ) : ℕ := z * (2 * R + 1 - z)
/-- Improved root-path length bound `I_R(z) = (z - 1)(2R - z) + 1`. -/
@[expose] def boundI (R z : ℕ) : ℕ := (z - 1) * (2 * R - z) + 1
/-- Positive-return arm-length bound `W_R(w) = R + (R - w)^2`. -/
@[expose] def boundW (R w : ℕ) : ℕ := R + (R - w) ^ 2
/-- Maximum ordinary depth bound `A_R = R(R + 1)`. -/
@[expose] def boundA (R : ℕ) : ℕ := R * (R + 1)
/-- Maximum improved depth bound `F_R = R^2 - R + 1`. -/
@[expose] def boundF (R : ℕ) : ℕ := R * R - R + 1
lemma boundC_def (R z : ℕ) : boundC R z = z * (2 * R + 1 - z) := rfl
lemma boundI_def (R z : ℕ) : boundI R z = (z - 1) * (2 * R - z) + 1 := rfl
lemma boundW_def (R w : ℕ) : boundW R w = R + (R - w) ^ 2 := rfl
lemma boundA_def (R : ℕ) : boundA R = R * (R + 1) := rfl
lemma boundF_def (R : ℕ) : boundF R = R * R - R + 1 := rfl
@[simp] lemma boundC_zero (R : ℕ) : boundC R 0 = 0 := by simp [boundC]
lemma boundC_one (R : ℕ) : boundC R 1 = 2 * R := by simp [boundC]
@[simp] lemma boundI_one (R : ℕ) : boundI R 1 = 1 := by simp [boundI]
@[simp] lemma boundW_self (R : ℕ) : boundW R R = R := by simp [boundW]
lemma boundC_self (R : ℕ) : boundC R R = boundA R := by
  simp only [boundC, boundA]; zify [show R ≤ 2 * R + 1 by omega]; ring
lemma boundI_self {R : ℕ} (hR : 1 ≤ R) : boundI R R = boundF R := by
  simp only [boundI, boundF]
  zify [hR, show R ≤ 2 * R by omega, show R ≤ R * R by nlinarith]; ring
lemma boundW_one {R : ℕ} (hR : 1 ≤ R) : boundW R 1 = boundF R := by
  simp only [boundW, boundF]; zify [hR, show R ≤ R * R by nlinarith]; ring
lemma boundC_add_deficit {R z : ℕ} (hzR : z ≤ R) :
    boundC R z + (R - z) * (R - z + 1) = boundA R := by
  simp only [boundC, boundA]; zify [hzR, show z ≤ 2 * R + 1 by omega]; ring
lemma coe_boundC_sub_boundA {R z : ℕ} (hzR : z ≤ R) :
    (boundC R z : ℤ) - (boundA R : ℤ) = -(((R : ℤ) - z) * ((R : ℤ) - z + 1)) := by
  have h := congrArg (Nat.cast (R := ℤ)) (boundC_add_deficit hzR); push_cast [hzR] at h; linarith
lemma boundI_add_deficit {R z : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R) :
    boundI R z + (R - z) * (R - z + 1) = boundF R := by
  simp only [boundI, boundF]
  zify [hz, hzR, show z ≤ 2 * R by omega, show R ≤ R * R by nlinarith]; ring
lemma coe_boundI_sub_boundF {R z : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R) :
    (boundI R z : ℤ) - (boundF R : ℤ) = -(((R : ℤ) - z) * ((R : ℤ) - z + 1)) := by
  have h := congrArg (Nat.cast (R := ℤ)) (boundI_add_deficit hz hzR)
  push_cast [hzR] at h; linarith
lemma boundC_pred_add_two_mul {R z : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R) :
    boundC (R - 1) (z - 1) + 2 * R = boundC R z := by
  simp only [boundC]
  zify [hz, hz.trans hzR, show z - 1 ≤ 2 * (R - 1) + 1 by omega, show z ≤ 2 * R + 1 by omega]
  ring
lemma boundC_pred_add_one {R z : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R) :
    boundC (R - 1) (z - 1) + 1 = boundI R z := by
  simp only [boundC, boundI]
  zify [hz, hz.trans hzR, show z - 1 ≤ 2 * (R - 1) + 1 by omega, show z ≤ 2 * R by omega]; ring
lemma boundI_pred_add_two_mul_sub_two {R z : ℕ} (hz : 2 ≤ z) (hzR : z ≤ R) :
    boundI (R - 1) (z - 1) + 2 * R - 2 = boundI R z := by
  simp only [boundI]; zify [show 1 ≤ z by omega, show 1 ≤ z - 1 by omega, show 1 ≤ R by omega,
    show z - 1 ≤ 2 * (R - 1) by omega, show z ≤ 2 * R by omega,
    show 2 ≤ (z - 1 - 1) * (2 * (R - 1) - (z - 1)) + 1 + 2 * R by omega]; ring
lemma boundW_pred_add_one {R w : ℕ} (hw : 2 ≤ w) (hwR : w ≤ R) :
    boundW (R - 1) (w - 1) + 1 = boundW R w := by
  simp only [boundW]; rw [show R - 1 - (w - 1) = R - w by omega]; omega
lemma boundA_pred_add_one {R : ℕ} (hR : 1 ≤ R) : boundA (R - 1) + 1 = boundW R 1 := by
  simp only [boundA, boundW]; zify [hR]; ring
lemma boundA_pred_add_two_mul {R : ℕ} (hR : 1 ≤ R) : boundA (R - 1) + 2 * R = boundA R := by
  simp only [boundA]; zify [hR]; ring
lemma boundC_pred_add_two_mul_depth {R z : ℕ} (hzR : z + 1 ≤ R) :
    boundC (R - 1) z + 2 * z = boundC R z := by
  simp only [boundC]; zify [show 1 ≤ R by omega, show z ≤ 2 * (R - 1) + 1 by omega,
    show z ≤ 2 * R + 1 by omega]; ring
lemma boundC_mono_left {R₁ R₂ z : ℕ} (hR : R₁ ≤ R₂) : boundC R₁ z ≤ boundC R₂ z :=
  Nat.mul_le_mul_left z (by omega)
lemma boundC_mono_right {R z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) (hzR : z₂ ≤ R) :
    boundC R z₁ ≤ boundC R z₂ := by
  have := boundC_add_deficit (hz.trans hzR); have := boundC_add_deficit hzR
  have := Nat.mul_le_mul (show R - z₂ ≤ R - z₁ by omega) (show R - z₂ + 1 ≤ R - z₁ + 1 by omega)
  omega
lemma boundC_le_boundA {R z : ℕ} (hzR : z ≤ R) : boundC R z ≤ boundA R :=
  boundC_self R ▸ boundC_mono_right hzR le_rfl
lemma boundI_mono_left {R₁ R₂ z : ℕ} (hR : R₁ ≤ R₂) : boundI R₁ z ≤ boundI R₂ z :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (z - 1) (by omega)) 1
lemma boundI_mono_right {R z₁ z₂ : ℕ} (hz1 : 1 ≤ z₁) (hz : z₁ ≤ z₂) (hzR : z₂ ≤ R) :
    boundI R z₁ ≤ boundI R z₂ := by
  have := boundI_add_deficit hz1 (hz.trans hzR); have := boundI_add_deficit (hz1.trans hz) hzR
  have := Nat.mul_le_mul (show R - z₂ ≤ R - z₁ by omega) (show R - z₂ + 1 ≤ R - z₁ + 1 by omega)
  omega
lemma boundI_le_boundF {R z : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R) : boundI R z ≤ boundF R :=
  boundI_self (hz.trans hzR) ▸ boundI_mono_right hz hzR le_rfl
lemma boundW_mono_left {R₁ R₂ w : ℕ} (hR : R₁ ≤ R₂) : boundW R₁ w ≤ boundW R₂ w :=
  Nat.add_le_add hR (Nat.pow_le_pow_left (by omega) 2)
lemma boundW_anti_right {R w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) : boundW R w₂ ≤ boundW R w₁ :=
  Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) R
lemma boundA_mono {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) : boundA R₁ ≤ boundA R₂ :=
  Nat.mul_le_mul hR (by omega)
lemma boundF_mono {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) : boundF R₁ ≤ boundF R₂ := by
  simp only [boundF]; zify [show R₁ ≤ R₁ * R₁ by nlinarith, show R₂ ≤ R₂ * R₂ by nlinarith]
  rcases eq_or_lt_of_le hR with rfl | _ <;> [exact le_rfl; nlinarith]
lemma boundF_le_boundA {R : ℕ} (hR : 1 ≤ R) : boundF R ≤ boundA R := by
  simp only [boundF, boundA]; zify [show R ≤ R * R by nlinarith]; nlinarith
lemma boundI_le_boundC {R z : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R) : boundI R z ≤ boundC R z := by
  rw [← boundC_pred_add_one hz hzR, ← boundC_pred_add_two_mul hz hzR]; omega
lemma le_boundI {R w : ℕ} (hw : 1 ≤ w) (hwR : w ≤ R) : w ≤ boundI R w := by
  simp only [boundI]; zify [hw, show w ≤ 2 * R by omega]; nlinarith
lemma le_boundW {R w : ℕ} (hwR : w ≤ R) : w ≤ boundW R w := hwR.trans (Nat.le_add_right R _)
lemma two_mul_add_one_sub_le_boundC {R j : ℕ} (hj : 1 ≤ j) : 2 * R + 1 - j ≤ boundC R j := by
  simpa only [boundC, one_mul] using Nat.mul_le_mul_right (2 * R + 1 - j) hj
lemma two_mul_add_one_sub_le_boundI {R j : ℕ} (hj : 2 ≤ j) (hjR : j ≤ R) :
    2 * R + 1 - j ≤ boundI R j := by
  simp only [boundI]
  zify [show 1 ≤ j by omega, show j ≤ 2 * R by omega, show j ≤ 2 * R + 1 by omega]; nlinarith
end ArithmeticBounds

section GraphConstructorAndShortening
/-- Construct a multigraph on `verts` and `edges` from unordered endpoint pairs `ends e`. -/
@[expose] def mkGraphOfEnds {V E : Type*} (verts : Set V) (edges : Set E) (ends : E → Sym2 V)
    (hends : ∀ e ∈ edges, ∀ x ∈ ends e, x ∈ verts) : Graph V E where
  vertexSet := verts; edgeSet := edges; IsLink e x y := e ∈ edges ∧ s(x, y) = ends e
  isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨he, hxy⟩ ↦ ⟨he, Sym2.eq_swap.trans hxy⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.2.trans h2.2.symm)).imp And.left And.left
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ Sym2.ind (fun x y ↦ ⟨x, y, he, rfl⟩) (ends e), fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ x y h := hends _ h.1 x (h.2 ▸ Sym2.mem_mk_left x y)
@[simp] lemma vertexSet_mkGraphOfEnds {V E : Type*} (verts : Set V) (edges : Set E)
    (ends : E → Sym2 V) (hends : ∀ e ∈ edges, ∀ x ∈ ends e, x ∈ verts) :
    V(mkGraphOfEnds verts edges ends hends) = verts := rfl
@[simp] lemma edgeSet_mkGraphOfEnds {V E : Type*} (verts : Set V) (edges : Set E)
    (ends : E → Sym2 V) (hends : ∀ e ∈ edges, ∀ x ∈ ends e, x ∈ verts) :
    E(mkGraphOfEnds verts edges ends hends) = edges := rfl
@[simp] lemma mkGraphOfEnds_isLink {V E : Type*} (verts : Set V) (edges : Set E)
    (ends : E → Sym2 V) (hends : ∀ e ∈ edges, ∀ x ∈ ends e, x ∈ verts) (e : E) (x y : V) :
    (mkGraphOfEnds verts edges ends hends).IsLink e x y ↔ e ∈ edges ∧ s(x, y) = ends e := Iff.rfl
lemma loopless_mkGraphOfEnds {V E : Type*} {verts : Set V} {edges : Set E} {ends : E → Sym2 V}
    {hends : ∀ e ∈ edges, ∀ x ∈ ends e, x ∈ verts} (hdiag : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (mkGraphOfEnds verts edges ends hends).Loopless :=
  ⟨fun e _ h ↦ hdiag e h.1 (h.2 ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

variable {α β : Type*} {G : Graph α β}
lemma followsOrientation_dropUntil [DecidableEq α] {o : G.Orientation} {x y a : α}
    {p : G.Walk x y} (hp : p.FollowsOrientation o) (ha : a ∈ p.support) :
    (p.dropUntil a ha).FollowsOrientation o := by
  induction p with
  | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at ha; subst ha; simp
  | @cons x _ _ e h q ih =>
    by_cases hxa : x = a
    · subst hxa; simpa using hp
    · rw [Graph.Walk.dropUntil_cons_of_ne e h q hxa ha]
      exact ih ((Graph.Walk.followsOrientation_cons h q).mp hp).2.2 _
lemma followsOrientation_bypass [DecidableEq α] {o : G.Orientation} {x y : α}
    {p : G.Walk x y} (hp : p.FollowsOrientation o) : p.bypass.FollowsOrientation o := by
  induction p with
  | nil => simp
  | @cons x _ _ e h q ih =>
    have hp' := (Graph.Walk.followsOrientation_cons h q).mp hp
    rw [Graph.Walk.bypass_cons]; split_ifs with hx
    · exact followsOrientation_dropUntil (ih hp'.2.2) hx
    · exact (Graph.Walk.followsOrientation_cons h q.bypass).mpr ⟨hp'.1, hp'.2.1, ih hp'.2.2⟩
/-- Shorten `w : G.Walk x y` avoiding `z` while preserving a final edge `e` from `y` to `z`. -/
noncomputable def shortenKeepLast {x y z : α} {e : β} (w : G.Walk x y) (h : G.IsLink e y z) :
    G.Walk x z := by classical exact w.bypass.append h.toWalk
lemma shortenKeepLast_isPath {x y z : α} {e : β} {w : G.Walk x y} {h : G.IsLink e y z}
    (hz : z ∉ w.support) : (shortenKeepLast w h).IsPath := by
  classical
  rw [shortenKeepLast, Graph.Walk.isPath_def, Graph.Walk.support_append,
    Graph.IsLink.support_toWalk, List.tail_cons, List.nodup_append]
  refine ⟨w.bypass_isPath.support_nodup, List.nodup_singleton z, fun u hu v hv huv ↦ ?_⟩
  simp only [List.mem_singleton] at hv; subst huv hv
  exact hz (w.support_bypass_subset_support hu)
lemma shortenKeepLast_followsOrientation {o : G.Orientation} {x y z : α} {e : β}
    {w : G.Walk x y} {h : G.IsLink e y z} (hw : w.FollowsOrientation o)
    (he : h.toWalk.FollowsOrientation o) : (shortenKeepLast w h).FollowsOrientation o := by
  classical exact (Graph.Walk.followsOrientation_append ..).mpr ⟨followsOrientation_bypass hw, he⟩
lemma shortenKeepLast_length_le {x y z : α} {e : β} (w : G.Walk x y) (h : G.IsLink e y z) :
    (shortenKeepLast w h).length ≤ w.length + 1 := by
  classical simpa [shortenKeepLast] using Nat.add_le_add_right w.length_bypass_le_length 1
lemma shortenKeepLast_edges {x y z : α} {e : β} (w : G.Walk x y) (h : G.IsLink e y z) :
    ∃ es : List β, (shortenKeepLast w h).edges = es ++ [e] ∧ es ⊆ w.edges := by
  classical exact ⟨w.bypass.edges, by simp [shortenKeepLast], w.edges_bypass_subset_edges⟩
/-- Shorten `w : G.Walk y x` avoiding `z` while preserving an initial edge `e` from `z` to `y`. -/
noncomputable def shortenKeepFirst {z y x : α} {e : β} (h : G.IsLink e z y) (w : G.Walk y x) :
    G.Walk z x := by classical exact .cons e h w.bypass
lemma shortenKeepFirst_isPath {z y x : α} {e : β} {h : G.IsLink e z y} {w : G.Walk y x}
    (hz : z ∉ w.support) : (shortenKeepFirst h w).IsPath := by
  classical
  exact (Graph.Walk.isPath_cons ..).mpr
    ⟨w.bypass_isPath, fun hm ↦ hz (w.support_bypass_subset_support hm)⟩
lemma shortenKeepFirst_followsOrientation {o : G.Orientation} {z y x : α} {e : β}
    {h : G.IsLink e z y} {w : G.Walk y x} (he : h.toWalk.FollowsOrientation o)
    (hw : w.FollowsOrientation o) : (shortenKeepFirst h w).FollowsOrientation o := by
  classical
  have he' := (Graph.IsLink.followsOrientation_toWalk_iff h).mp he
  exact (Graph.Walk.followsOrientation_cons ..).mpr ⟨he'.1, he'.2, followsOrientation_bypass hw⟩
lemma shortenKeepFirst_length_le {z y x : α} {e : β} (h : G.IsLink e z y) (w : G.Walk y x) :
    (shortenKeepFirst h w).length ≤ w.length + 1 := by
  classical simpa [shortenKeepFirst] using Nat.add_le_add_right w.length_bypass_le_length 1
lemma shortenKeepFirst_edges {z y x : α} {e : β} (h : G.IsLink e z y) (w : G.Walk y x) :
    ∃ es : List β, (shortenKeepFirst h w).edges = e :: es ∧ es ⊆ w.edges := by
  classical exact ⟨w.bypass.edges, by simp [shortenKeepFirst], w.edges_bypass_subset_edges⟩
end GraphConstructorAndShortening

section ArmedRootedGraph
/-- A finite loopless connected bridgeless multigraph on `Graph (α ⊕ ℕ) (β ⊕ ℕ)` with a
specified root and prescribed pairs of internally disjoint geodesic degree-two artificial arms. -/
structure ArmedRootedGraph (α β : Type*) where
  /-- Underlying multigraph with ordinary (`Sum.inl`) and artificial (`Sum.inr`) nodes/edges. -/
  graph : Graph (α ⊕ ℕ) (β ⊕ ℕ)
  loopless : graph.Loopless
  finite_verts : Finite V(graph)
  finite_edges : Finite E(graph)
  connected : graph.Connected
  bridgeless : ∀ e, ¬ graph.IsBridge e
  /-- Designated root vertex of the rooted multigraph. -/
  root : α ⊕ ℕ
  root_mem : root ∈ V(graph)
  /-- Ordinary attachment vertices having prescribed geodesic arm pairs to `root`. -/
  armTargets : Set (α ⊕ ℕ)
  armTargets_subset : armTargets ⊆ V(graph) \ {root}
  armTargets_inl : ∀ s ∈ armTargets, ∃ s₀ : α, s = Sum.inl s₀
  /-- Primary geodesic arm from `root` to `s ∈ armTargets`. -/
  mainArm : ∀ s, s ∈ armTargets → graph.Walk root s
  /-- Secondary geodesic arm from `root` to `s ∈ armTargets`. -/
  secArm : ∀ s, s ∈ armTargets → graph.Walk root s
  mainArm_isPath : ∀ s (hs : s ∈ armTargets), (mainArm s hs).IsPath
  secArm_isPath : ∀ s (hs : s ∈ armTargets), (secArm s hs).IsPath
  mainArm_length : ∀ s (hs : s ∈ armTargets), (mainArm s hs).length = graph.dist root s
  secArm_length : ∀ s (hs : s ∈ armTargets), (secArm s hs).length = graph.dist root s
  mainArm_edges_inr :
    ∀ s (hs : s ∈ armTargets), ∀ e ∈ (mainArm s hs).edges, ∃ k : ℕ, e = Sum.inr k
  secArm_edges_inr :
    ∀ s (hs : s ∈ armTargets), ∀ e ∈ (secArm s hs).edges, ∃ k : ℕ, e = Sum.inr k
  arms_disjoint_edges : ∀ s (hs : s ∈ armTargets),
    List.Disjoint (mainArm s hs).edges (secArm s hs).edges
  arms_internallyDisjoint :
    ∀ s (hs : s ∈ armTargets), (mainArm s hs).InternallyDisjoint (secArm s hs)
  arms_ne_disjoint_edges : ∀ s₁ (hs₁ : s₁ ∈ armTargets) s₂ (hs₂ : s₂ ∈ armTargets), s₁ ≠ s₂ →
    ∀ e ∈ (mainArm s₁ hs₁).edges ++ (secArm s₁ hs₁).edges,
      e ∉ (mainArm s₂ hs₂).edges ++ (secArm s₂ hs₂).edges
  arms_ne_disjoint_support : ∀ s₁ (hs₁ : s₁ ∈ armTargets) s₂ (hs₂ : s₂ ∈ armTargets), s₁ ≠ s₂ →
    ∀ u ∈ (mainArm s₁ hs₁).support ++ (secArm s₁ hs₁).support,
      u ∈ (mainArm s₂ hs₂).support ++ (secArm s₂ hs₂).support → u = root
  mainArm_interior : ∀ s (hs : s ∈ armTargets), ∀ u ∈ (mainArm s hs).support, u ≠ root → u ≠ s →
    (∃ k : ℕ, u = Sum.inr k) ∧ ∀ e w, graph.IsLink e u w → e ∈ (mainArm s hs).edges
  secArm_interior : ∀ s (hs : s ∈ armTargets), ∀ u ∈ (secArm s hs).support, u ≠ root → u ≠ s →
    (∃ k : ℕ, u = Sum.inr k) ∧ ∀ e w, graph.IsLink e u w → e ∈ (secArm s hs).edges
  ordVerts_inl : ∀ v ∈ V(graph), v ≠ root → (∀ s (hs : s ∈ armTargets),
      (v ∈ (mainArm s hs).support → v = s) ∧ (v ∈ (secArm s hs).support → v = s)) →
    ∃ x : α, v = Sum.inl x
  ordEdges_inl : ∀ e ∈ E(graph),
    (∀ s (hs : s ∈ armTargets), e ∉ (mainArm s hs).edges ∧ e ∉ (secArm s hs).edges) →
    ∃ e₀ : β, e = Sum.inl e₀

namespace ArmedRootedGraph
variable {α β : Type*} (J : ArmedRootedGraph α β)
scoped instance instLoopless : J.graph.Loopless := J.loopless
scoped instance instFiniteVerts : Finite V(J.graph) := J.finite_verts
scoped instance instFiniteEdges : Finite E(J.graph) := J.finite_edges
/-- Artificial internal vertices of all prescribed arms in `J`. -/
def armInteriors : Set (α ⊕ ℕ) :=
  {u | ∃ s, ∃ hs : s ∈ J.armTargets,
    (u ∈ (J.mainArm s hs).support ∨ u ∈ (J.secArm s hs).support) ∧ u ≠ J.root ∧ u ≠ s}
/-- Artificial edges belonging to all prescribed arms in `J`. -/
def armEdges : Set (β ⊕ ℕ) :=
  {e | ∃ s, ∃ hs : s ∈ J.armTargets, e ∈ (J.mainArm s hs).edges ∨ e ∈ (J.secArm s hs).edges}
/-- Ordinary vertices of `J`: actual non-root vertices outside `armInteriors`. -/
def ordVerts : Set (α ⊕ ℕ) := V(J.graph) \ ({J.root} ∪ J.armInteriors)
/-- Ordinary edges of `J`: actual edges outside `armEdges`. -/
def ordEdges : Set (β ⊕ ℕ) := E(J.graph) \ J.armEdges
lemma armInteriors_def : J.armInteriors = {u | ∃ s, ∃ hs : s ∈ J.armTargets,
    (u ∈ (J.mainArm s hs).support ∨ u ∈ (J.secArm s hs).support) ∧ u ≠ J.root ∧ u ≠ s} := (rfl)
lemma armEdges_def : J.armEdges = {e | ∃ s, ∃ hs : s ∈ J.armTargets,
    e ∈ (J.mainArm s hs).edges ∨ e ∈ (J.secArm s hs).edges} := (rfl)
lemma ordVerts_def : J.ordVerts = V(J.graph) \ ({J.root} ∪ J.armInteriors) := (rfl)
lemma ordEdges_def : J.ordEdges = E(J.graph) \ J.armEdges := (rfl)
lemma armInteriors_subset : J.armInteriors ⊆ V(J.graph) := by
  rintro u ⟨s, hs, hm | hm, -, -⟩ <;> exact Graph.Walk.support_subset_vertexSet _ J.root_mem u hm
lemma armEdges_subset : J.armEdges ⊆ E(J.graph) := by
  rintro e ⟨s, hs, hm | hm⟩ <;> exact Graph.Walk.edges_subset_edgeSet _ hm
lemma ordVerts_subset : J.ordVerts ⊆ V(J.graph) := sdiff_subset
lemma ordEdges_subset : J.ordEdges ⊆ E(J.graph) := sdiff_subset
lemma root_notMem_ordVerts : J.root ∉ J.ordVerts := by simp [ordVerts_def]
lemma armInteriors_inr {u : α ⊕ ℕ} (hu : u ∈ J.armInteriors) : ∃ k : ℕ, u = Sum.inr k := by
  rcases hu with ⟨s, hs, hm | hm, hnr, hns⟩
  · exact (J.mainArm_interior s hs u hm hnr hns).1
  · exact (J.secArm_interior s hs u hm hnr hns).1
@[simp] lemma notMem_armInteriors_inl (x : α) : Sum.inl x ∉ J.armInteriors := fun h ↦ by
  obtain ⟨_, hk⟩ := J.armInteriors_inr h; cases hk
@[simp] lemma mem_ordVerts_inl_iff (x : α) :
    Sum.inl x ∈ J.ordVerts ↔ Sum.inl x ∈ V(J.graph) ∧ Sum.inl x ≠ J.root := by simp [ordVerts_def]
lemma armEdges_inr {e : β ⊕ ℕ} (he : e ∈ J.armEdges) : ∃ k : ℕ, e = Sum.inr k := by
  rcases he with ⟨s, hs, hm | hm⟩
  · exact J.mainArm_edges_inr s hs e hm
  · exact J.secArm_edges_inr s hs e hm
@[simp] lemma notMem_armEdges_inl (e₀ : β) : Sum.inl e₀ ∉ J.armEdges := fun h ↦ by
  obtain ⟨_, hk⟩ := J.armEdges_inr h; cases hk
@[simp] lemma mem_ordEdges_inl_iff (e₀ : β) :
    Sum.inl e₀ ∈ J.ordEdges ↔ Sum.inl e₀ ∈ E(J.graph) := by simp [ordEdges_def]
lemma ordVerts_eq_inl {v : α ⊕ ℕ} (hv : v ∈ J.ordVerts) : ∃ x : α, v = Sum.inl x := by
  rcases hv with ⟨hvV, hnot⟩; simp only [mem_union, mem_singleton_iff, not_or] at hnot
  exact J.ordVerts_inl v hvV hnot.1 fun s hs ↦
    ⟨fun hm ↦ by_contra fun hvs ↦ hnot.2 ⟨s, hs, Or.inl hm, hnot.1, hvs⟩,
     fun hm ↦ by_contra fun hvs ↦ hnot.2 ⟨s, hs, Or.inr hm, hnot.1, hvs⟩⟩
lemma ordEdges_eq_inl {e : β ⊕ ℕ} (he : e ∈ J.ordEdges) : ∃ e₀ : β, e = Sum.inl e₀ :=
  J.ordEdges_inl e he.1 fun s hs ↦
    ⟨fun hm ↦ he.2 ⟨s, hs, Or.inl hm⟩, fun hm ↦ he.2 ⟨s, hs, Or.inr hm⟩⟩
lemma armTargets_subset_ordVerts : J.armTargets ⊆ J.ordVerts := fun s hs ↦ by
  obtain ⟨s₀, rfl⟩ := J.armTargets_inl s hs
  exact (J.mem_ordVerts_inl_iff s₀).mpr (J.armTargets_subset hs)
lemma ordEdges_endpoints {e : β ⊕ ℕ} {x y : α ⊕ ℕ} (he : e ∈ J.ordEdges)
    (hlink : J.graph.IsLink e x y) :
    (x ∈ J.ordVerts ∨ x = J.root) ∧ (y ∈ J.ordVerts ∨ y = J.root) := by
  have hni : ∀ u w, J.graph.IsLink e u w → u ∉ J.armInteriors := by
    rintro u w hlu ⟨s, hs, hm | hm, hnr, hns⟩
    · exact he.2 ⟨s, hs, Or.inl ((J.mainArm_interior s hs u hm hnr hns).2 e w hlu)⟩
    · exact he.2 ⟨s, hs, Or.inr ((J.secArm_interior s hs u hm hnr hns).2 e w hlu)⟩
  exact ⟨(em (x = J.root)).symm.imp_left fun hxr ↦ ⟨hlink.left_mem, by simp [hxr, hni x y hlink]⟩,
    (em (y = J.root)).symm.imp_left fun hyr ↦
      ⟨hlink.right_mem, by simp [hyr, hni y x hlink.symm]⟩⟩
lemma ordEdges_of_isLink_ordVerts {e : β ⊕ ℕ} {x y : α ⊕ ℕ} (hlink : J.graph.IsLink e x y)
    (hx : x ∈ J.ordVerts) (hy : y ∈ J.ordVerts) : e ∈ J.ordEdges := by
  refine ⟨hlink.edge_mem, fun ⟨s, hs, hm⟩ ↦ ?_⟩
  have heq : ∀ {arm : J.graph.Walk J.root s},
      (∀ u ∈ arm.support, u ≠ J.root → u ≠ s → u ∈ J.armInteriors) → e ∈ arm.edges → False := by
    intro arm hint he_arm
    obtain ⟨u, v, huv, p₁, p₂, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he_arm
    have hend : ∀ {z}, z ∈ J.ordVerts → z ∈ (p₁.append (.cons e huv p₂)).support → z = s :=
      fun hz hzm ↦ by_contra fun hzs ↦
        hz.2 (Or.inr (hint _ hzm (fun hzr ↦ hz.2 (Or.inl hzr)) hzs))
    have hu_arm : u ∈ (p₁.append (.cons e huv p₂)).support := by simp [Graph.Walk.support_append]
    have hv_arm : v ∈ (p₁.append (.cons e huv p₂)).support := by
      simp [Graph.Walk.support_append, Graph.Walk.support_cons]
    rcases hlink.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact huv.ne (by first
        | exact (hend hx hu_arm).trans (hend hy hv_arm).symm
        | exact (hend hy hu_arm).trans (hend hx hv_arm).symm)
  exact hm.elim (heq fun u hu hnr hns ↦ ⟨s, hs, Or.inl hu, hnr, hns⟩)
    (heq fun u hu hnr hns ↦ ⟨s, hs, Or.inr hu, hnr, hns⟩)
lemma pos_dist_of_mem_armTargets {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) :
    1 ≤ J.graph.dist J.root s :=
  (J.connected.reachable J.root_mem (J.armTargets_subset hs).1).pos_dist_of_ne
    (Ne.symm (J.armTargets_subset hs).2)
lemma mainArm_length_pos {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) : 1 ≤ (J.mainArm s hs).length :=
  J.mainArm_length s hs ▸ J.pos_dist_of_mem_armTargets hs
lemma secArm_length_pos {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) : 1 ≤ (J.secArm s hs).length :=
  J.secArm_length s hs ▸ J.pos_dist_of_mem_armTargets hs
/-- Each prescribed arm pair forms a simple cycle through `root` and `s`. -/
lemma armPair_isCycle {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) :
    ((J.mainArm s hs).append (J.secArm s hs).reverse).IsCycle := by
  refine Graph.Walk.IsPath.isCycle_append (J.mainArm_isPath s hs)
    ((Graph.Walk.isPath_reverse _).mpr (J.secArm_isPath s hs)) ?_
    (fun e he1 he2 ↦ J.arms_disjoint_edges s hs he1 (by simpa using he2))
    (Or.inl (J.mainArm_length_pos hs))
  intro u hu1 hu2
  have hm2 : u ∈ (J.secArm s hs).support := by
    have := List.mem_of_mem_tail hu2; rwa [Graph.Walk.support_reverse, List.mem_reverse] at this
  rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs) u
    (List.mem_of_mem_tail hu1) hm2 with rfl | hus
  · have hnd := (J.mainArm_isPath s hs).support_nodup
    rw [← (J.mainArm s hs).cons_tail_support, List.nodup_cons] at hnd; exact hnd.1 hu1
  · subst u; have hnd := ((Graph.Walk.isPath_reverse _).mpr (J.secArm_isPath s hs)).support_nodup
    rw [← (J.secArm s hs).reverse.cons_tail_support, List.nodup_cons] at hnd; exact hnd.1 hu2
/-- Fresh artificial index bound: all `Sum.inr k` vertices and edges of `J.graph` have `k < N`. -/
theorem exists_fresh_bound :
    ∃ N : ℕ, (∀ k, Sum.inr k ∈ V(J.graph) → k < N) ∧ (∀ k, Sum.inr k ∈ E(J.graph) → k < N) := by
  classical
  have hVf := (Set.toFinite V(J.graph)).preimage Sum.inr_injective.injOn
  have hEf := (Set.toFinite E(J.graph)).preimage Sum.inr_injective.injOn
  exact ⟨(hVf.toFinset ∪ hEf.toFinset).sup id + 1,
    fun k hk ↦ Nat.lt_add_one_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_left _ (hVf.mem_toFinset.mpr hk))),
    fun k hk ↦ Nat.lt_add_one_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_right _ (hEf.mem_toFinset.mpr hk)))⟩

private lemma splitArmWalk_interior {r₀ u v v₂ z : α ⊕ ℕ} {f₁ f₂ : β ⊕ ℕ}
    {arm : J.graph.Walk r₀ z} {pref : J.graph.Walk r₀ u}
    {hf₁ : J.graph.IsLink f₁ u v} {hf₂ : J.graph.IsLink f₂ v v₂} {rem : J.graph.Walk v₂ z}
    (hsplit : arm = pref.append (.cons f₁ hf₁ (.cons f₂ hf₂ rem))) (hp : arm.IsPath) :
    v ∈ arm.support ∧ v ≠ r₀ ∧ v ≠ z ∧
      ∀ g x', J.graph.IsLink g v x' → g ∈ arm.edges → g = f₁ ∨ g = f₂ := by
  subst hsplit; have hnd := hp.support_nodup
  rw [Graph.Walk.support_append, Graph.Walk.support_cons, Graph.Walk.support_cons,
    List.tail_cons, List.nodup_append] at hnd
  have hnd2 := List.nodup_cons.mp hnd.2.1
  refine ⟨by simp [Graph.Walk.support_append, Graph.Walk.support_cons],
    fun hvr ↦ hnd.2.2 r₀ pref.start_mem_support r₀ (hvr ▸ by simp) rfl,
    fun hvz ↦ hnd2.1 (hvz ▸ rem.end_mem_support), fun g x' hgv hg ↦ ?_⟩
  rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_cons,
    List.mem_append, List.mem_cons, List.mem_cons] at hg
  rcases hg with hgp | rfl | rfl | hgr
  · exact (hnd.2.2 v (pref.mem_support_of_isLink_of_mem_edges hgv hgp) v (by simp) rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hnd2.1 (rem.mem_support_of_isLink_of_mem_edges hgv hgr)).elim

private lemma arm_props_of_eq {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) :
    arm.IsPath ∧ (∀ u ∈ arm.support, u ≠ J.root → u ≠ s → u ∈ J.armInteriors) ∧
      (∀ u ∈ arm.support, u ≠ J.root → u ≠ s → ∀ e w, J.graph.IsLink e u w → e ∈ arm.edges) := by
  rcases harm with rfl | rfl
  · exact ⟨J.mainArm_isPath s hs, fun u hu hnr hns ↦ ⟨s, hs, Or.inl hu, hnr, hns⟩,
      fun u hu hnr hns ↦ (J.mainArm_interior s hs u hu hnr hns).2⟩
  · exact ⟨J.secArm_isPath s hs, fun u hu hnr hns ↦ ⟨s, hs, Or.inr hu, hnr, hns⟩,
      fun u hu hnr hns ↦ (J.secArm_interior s hs u hu hnr hns).2⟩

private lemma last_edge_mem_of_reverse_cons {a b c : α ⊕ ℕ} {e : β ⊕ ℕ} {w : J.graph.Walk a b}
    {he : J.graph.IsLink e b c} {r : J.graph.Walk c a} (hr : w.reverse = .cons e he r) :
    e ∈ w.edges := List.mem_reverse.mp (by
  have h := congrArg Graph.Walk.edges hr; rw [Graph.Walk.edges_reverse] at h; simp [h])

private lemma arm_avoid_of_root_notMem {s a b : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {arm : J.graph.Walk J.root s} (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    {w : J.graph.Walk a b} (hw : w.IsPath) (hroot : J.root ∉ w.support)
    (ha : a ∉ J.armInteriors) (hb : b ∉ J.armInteriors) :
    (∀ e ∈ arm.edges, e ∉ w.edges) ∧
      (∀ u ∈ arm.support, u ≠ J.root → u ≠ s → u ∉ w.support) := by
  classical
  obtain ⟨harm_path, harm_int, harm_deg⟩ := J.arm_props_of_eq hs harm
  have hstep : ∀ (n : ℕ) (u : α ⊕ ℕ) (pref : J.graph.Walk J.root u) (rem : J.graph.Walk u s),
      rem.length = n → arm = pref.append rem → u ∉ w.support →
      (∀ e ∈ pref.edges, e ∉ w.edges) → ∀ e ∈ rem.edges, e ∉ w.edges := by
    intro n; induction n with
    | zero => intro _ _ rem hn _ _ _; cases rem <;> simp_all
    | succ _ ih =>
      intro u pref rem hn hsplit hu_not hpref; cases rem with
      | nil => simp at hn
      | @cons _ v _ f hf rem' =>
        have hed : f ∉ w.edges := fun hfw ↦ hu_not (w.mem_support_of_isLink_of_mem_edges hf hfw)
        intro e he; rw [Graph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hed
        · have hv_not : v ∉ w.support := by
            cases hrem' : rem' with
            | nil => simp [hrem'] at he'
            | @cons _ v₂ _ f₂ hf₂ rem'' =>
              obtain ⟨hv_arm, hvr, hvs, hdeg2⟩ :=
                J.splitArmWalk_interior (hsplit.trans (by rw [hrem'])) harm_path
              intro hvw; let w₁ := w.takeUntil v hvw; let w₂ := w.dropUntil v hvw
              have hw_eq : w₁.append w₂ = w := w.takeUntil_append_dropUntil hvw
              cases hr₁ : w₁.reverse with
              | nil => exact ha ((w₁.eq_of_length_eq_zero (by
                  simpa using congrArg Graph.Walk.length hr₁)) ▸ harm_int _ hv_arm hvr hvs)
              | @cons _ u₁ _ e₁ he₁ _ =>
                cases hr₂ : w₂ with
                | nil => exact hb ((w₂.eq_of_length_eq_zero (by
                    simpa using congrArg Graph.Walk.length hr₂)).symm ▸ harm_int _ hv_arm hvr hvs)
                | @cons _ u₂ _ e₂ he₂ _ =>
                  have he₁_w₁ := J.last_edge_mem_of_reverse_cons hr₁
                  have he₂_w₂ : e₂ ∈ w₂.edges := by simp [hr₂]
                  have hw_ed : w.edges = w₁.edges ++ w₂.edges := by
                    rw [← hw_eq, Graph.Walk.edges_append]
                  rcases hdeg2 e₁ u₁ he₁ (harm_deg v hv_arm hvr hvs e₁ u₁ he₁) with rfl | rfl
                  · exact hed (hw_ed ▸ List.mem_append_left _ he₁_w₁)
                  · rcases hdeg2 e₂ u₂ he₂ (harm_deg v hv_arm hvr hvs e₂ u₂ he₂) with rfl | rfl
                    · exact hed (hw_ed ▸ List.mem_append_right _ he₂_w₂)
                    · exact List.disjoint_of_nodup_append
                        (hw_ed ▸ (Graph.Walk.isTrail_def _).mp hw.isTrail) he₁_w₁ he₂_w₂
          have hsplit' : arm = (pref.append hf.toWalk).append rem' := by
            rw [← Graph.Walk.append_assoc, Graph.IsLink.toWalk_eq_cons,
              Graph.Walk.cons_append, Graph.Walk.nil_append, hsplit]
          exact ih v (pref.append hf.toWalk) rem' (by simpa using hn) hsplit' hv_not
            (fun g hg ↦ by
              rw [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
                List.mem_singleton] at hg; exact hg.elim (hpref g) (· ▸ hed)) e he'
  have hedges := hstep arm.length J.root .nil arm rfl (by simp) hroot (by simp)
  refine ⟨hedges, fun u hu hnr hns huw ↦ ?_⟩; have hmem := harm_int u hu hnr hns
  cases hr₁ : (w.takeUntil u huw).reverse with
  | nil => exact ha hmem
  | @cons _ u₁ _ e₁ he₁ _ =>
    exact hedges e₁ (harm_deg u hu hnr hns e₁ u₁ he₁)
      (w.edges_takeUntil_subset_edges huw (J.last_edge_mem_of_reverse_cons hr₁))

/-- Any simple path in `J.graph` avoiding `root` with endpoints in `ordVerts` uses only
`ordEdges` and visits only `ordVerts`. -/
theorem ordPath_of_root_notMem {a b : α ⊕ ℕ} (ha : a ∈ J.ordVerts) (hb : b ∈ J.ordVerts)
    {w : J.graph.Walk a b} (hw : w.IsPath) (hroot : J.root ∉ w.support) :
    (∀ u ∈ w.support, u ∈ J.ordVerts) ∧ (∀ e ∈ w.edges, e ∈ J.ordEdges) := by
  have hav : ∀ {s} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s},
      arm = J.mainArm s hs ∨ arm = J.secArm s hs → _ := fun {s} hs {arm} harm ↦
    J.arm_avoid_of_root_notMem hs harm hw hroot
      (fun h ↦ ha.2 (Or.inr h)) (fun h ↦ hb.2 (Or.inr h))
  refine ⟨fun u huw ↦ ⟨w.support_subset_vertexSet ha.1 u huw, fun hm ↦ hm.elim (hroot <| · ▸ huw)
      fun ⟨s, hs, hum, hnr, hns⟩ ↦ hum.elim (fun h ↦ (hav hs (Or.inl rfl)).2 u h hnr hns huw)
        (fun h ↦ (hav hs (Or.inr rfl)).2 u h hnr hns huw)⟩,
    fun e hew ↦ ⟨w.edges_subset_edgeSet hew, fun ⟨s, hs, hem⟩ ↦
      hem.elim (fun h ↦ (hav hs (Or.inl rfl)).1 e h hew)
        (fun h ↦ (hav hs (Or.inr rfl)).1 e h hew)⟩⟩

private lemma arm_prefix_of_first_edge_mem {s x : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {arm : J.graph.Walk J.root s} (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    (hx : x ∉ J.armInteriors)
    {e₀ : β ⊕ ℕ} {y₀ : α ⊕ ℕ} {h₀ : J.graph.IsLink e₀ J.root y₀} {p₀ : J.graph.Walk y₀ x}
    (hp : (Graph.Walk.cons e₀ h₀ p₀).IsPath) (he₀ : e₀ ∈ arm.edges) :
    ∃ r : J.graph.Walk s x, Graph.Walk.cons e₀ h₀ p₀ = arm.append r := by
  obtain ⟨harm_path, harm_int, harm_deg⟩ := J.arm_props_of_eq hs harm
  cases harm_eq : arm with
  | nil => simp [harm_eq] at he₀
  | @cons _ v₀ _ f₀ hf₀ arm' =>
    have hroot_not := (Graph.Walk.isPath_cons .. |>.mp (harm_eq ▸ harm_path)).2
    have he₀_eq : e₀ = f₀ := by
      rw [harm_eq, Graph.Walk.edges_cons, List.mem_cons] at he₀
      exact he₀.elim id fun he₀' ↦
        (hroot_not (arm'.mem_support_of_isLink_of_mem_edges h₀ he₀')).elim
    subst he₀_eq; obtain rfl : y₀ = v₀ := h₀.right_unique hf₀
    have htail : ∀ (n : ℕ) (u : α ⊕ ℕ) (e_prev : β ⊕ ℕ) (u_prev : α ⊕ ℕ)
        (h_prev : J.graph.IsLink e_prev u_prev u) (pref : J.graph.Walk J.root u_prev)
        (rem : J.graph.Walk u s) (q : J.graph.Walk u x), rem.length = n →
        arm = pref.append (Graph.Walk.cons e_prev h_prev rem) →
        (Graph.Walk.cons e_prev h_prev q).IsPath → ∃ r : J.graph.Walk s x, q = rem.append r := by
      intro n; induction n with
      | zero => intro _ _ _ _ _ rem q hn _ _; cases rem <;> simp_all
      | succ _ ih =>
        intro u e_prev u_prev h_prev pref rem q hn hsplit hq; cases hrem : rem with
        | nil => simp [hrem] at hn
        | @cons _ v _ f₁ hf₁ rem' =>
          rw [hrem] at hn hsplit
          obtain ⟨hu_arm, hu_nr, hu_ns, hdeg2⟩ := J.splitArmWalk_interior hsplit harm_path
          cases hq_eq : q with
          | nil => exact (hx (harm_int x hu_arm hu_nr hu_ns)).elim
          | @cons _ y₁ _ e₁ he₁ q' =>
            rw [hq_eq] at hq
            have hq_tr := (Graph.Walk.isTrail_def _).mp hq.isTrail
            simp only [Graph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hq_tr
            obtain rfl : e₁ = f₁ := (hdeg2 e₁ y₁ he₁
              (harm_deg u hu_arm hu_nr hu_ns e₁ y₁ he₁)).resolve_left (Ne.symm hq_tr.1.1)
            obtain rfl : y₁ = v := he₁.right_unique hf₁
            have hsplit' : arm = (pref.append h_prev.toWalk).append (.cons e₁ hf₁ rem') := by
              rw [← Graph.Walk.append_assoc, Graph.IsLink.toWalk_eq_cons,
                Graph.Walk.cons_append, Graph.Walk.nil_append, hsplit]
            obtain ⟨r, hr⟩ := ih y₁ e₁ u hf₁ (pref.append h_prev.toWalk) rem' q'
              (by simpa using hn) hsplit' ((Graph.Walk.isPath_cons .. |>.mp hq).1)
            exact ⟨r, by simp [hr]⟩
    obtain ⟨r, hr⟩ := htail arm'.length y₀ e₀ J.root hf₀ .nil arm' p₀ rfl (by simp [harm_eq]) hp
    exact ⟨r, by simp [hr]⟩

/-- Complete classification of simple root-to-ordinary paths `p : J.graph.Walk J.root x`
(`x ∈ J.ordVerts`): either zero input (`Sum.inl e₀` then `ordVerts`/`ordEdges`) or positive input
(complete `mainArm` or `secArm` then `ordVerts`/`ordEdges`). -/
theorem isPath_from_root_cases {x : α ⊕ ℕ} (hx : x ∈ J.ordVerts) {p : J.graph.Walk J.root x}
    (hp : p.IsPath) :
    (∃ (e₀ : β) (y : α ⊕ ℕ) (h₀ : J.graph.IsLink (Sum.inl e₀) J.root y) (r : J.graph.Walk y x),
        p = .cons (Sum.inl e₀) h₀ r ∧ y ∈ J.ordVerts ∧ r.IsPath ∧
        (∀ u ∈ r.support, u ∈ J.ordVerts) ∧ (∀ e ∈ r.edges, e ∈ J.ordEdges)) ∨
      (∃ s, ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk s x,
        (p = (J.mainArm s hs).append r ∨ p = (J.secArm s hs).append r) ∧
        r.IsPath ∧ (∀ u ∈ r.support, u ∈ J.ordVerts) ∧ (∀ e ∈ r.edges, e ∈ J.ordEdges)) := by
  classical
  cases p with
  | nil => exact (J.root_notMem_ordVerts hx).elim
  | @cons _ y _ e₀ h₀ r =>
    have hp_cons := (Graph.Walk.isPath_cons e₀ h₀ r).mp hp
    by_cases he_arm : e₀ ∈ J.armEdges
    · right; rcases he_arm with ⟨s, hs, hwhich⟩
      let arm := if e₀ ∈ (J.mainArm s hs).edges then J.mainArm s hs else J.secArm s hs
      have harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs := by
        dsimp only [arm]; split_ifs <;> simp
      have he₀_mem : e₀ ∈ arm.edges := by
        dsimp only [arm]; split_ifs with hm <;> [exact hm; exact hwhich.resolve_left hm]
      obtain ⟨r', hr'⟩ :=
        J.arm_prefix_of_first_edge_mem hs harm (fun h ↦ hx.2 (Or.inr h)) hp he₀_mem
      have hnd := (hr' ▸ hp).support_nodup
      rw [Graph.Walk.support_append, List.nodup_append] at hnd
      have hr'_path : r'.IsPath := by
        rw [Graph.Walk.isPath_def, ← r'.cons_tail_support, List.nodup_cons]
        exact ⟨fun hsr ↦ hnd.2.2 s arm.end_mem_support s hsr rfl, hnd.2.1⟩
      have hroot_r' : J.root ∉ r'.support := by
        rw [Graph.Walk.mem_support_iff]
        exact fun h ↦ h.elim (fun hsr ↦ (J.armTargets_subset hs).2 hsr.symm)
          (fun htail ↦ hnd.2.2 J.root arm.start_mem_support J.root htail rfl)
      have hord := J.ordPath_of_root_notMem (J.armTargets_subset_ordVerts hs) hx hr'_path hroot_r'
      exact ⟨s, hs, r', harm.imp (fun h1 ↦ hr'.trans (congrArg (·.append r') h1))
        (fun h2 ↦ hr'.trans (congrArg (·.append r') h2)), hr'_path, hord.1, hord.2⟩
    · left; have he_ord : e₀ ∈ J.ordEdges := ⟨h₀.edge_mem, he_arm⟩
      obtain ⟨e_real, rfl⟩ := J.ordEdges_eq_inl he_ord
      have hy_ord := (J.ordEdges_endpoints he_ord h₀).2.resolve_right fun hyr ↦ h₀.ne hyr.symm
      have hord := J.ordPath_of_root_notMem hy_ord hx hp_cons.1 hp_cons.2
      exact ⟨e_real, y, h₀, r, rfl, hy_ord, hp_cons.1, hord.1, hord.2⟩

/-- Complete classification of simple ordinary-to-root return paths `q : J.graph.Walk x J.root`
(`x ∈ J.ordVerts`): either zero return or positive return ending with a reversed complete arm. -/
theorem isPath_to_root_cases {x : α ⊕ ℕ} (hx : x ∈ J.ordVerts) {q : J.graph.Walk x J.root}
    (hq : q.IsPath) :
    (∃ (e₀ : β) (y : α ⊕ ℕ) (h₀ : J.graph.IsLink (Sum.inl e₀) y J.root) (r : J.graph.Walk x y),
        q = r.append h₀.toWalk ∧ y ∈ J.ordVerts ∧ r.IsPath ∧
        (∀ u ∈ r.support, u ∈ J.ordVerts) ∧ (∀ e ∈ r.edges, e ∈ J.ordEdges)) ∨
      (∃ s, ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk x s,
        (q = r.append (J.mainArm s hs).reverse ∨ q = r.append (J.secArm s hs).reverse) ∧
        r.IsPath ∧ (∀ u ∈ r.support, u ∈ J.ordVerts) ∧ (∀ e ∈ r.edges, e ∈ J.ordEdges)) := by
  have hvs : ∀ {a b} {r : J.graph.Walk a b}, (∀ u ∈ r.support, u ∈ J.ordVerts) →
      ∀ u ∈ r.reverse.support, u ∈ J.ordVerts := fun hv u hu ↦
    hv u (by rwa [Graph.Walk.support_reverse, List.mem_reverse] at hu)
  have hes : ∀ {a b} {r : J.graph.Walk a b}, (∀ e ∈ r.edges, e ∈ J.ordEdges) →
      ∀ e ∈ r.reverse.edges, e ∈ J.ordEdges := fun he e' he'' ↦
    he e' (by rwa [Graph.Walk.edges_reverse, List.mem_reverse] at he'')
  rcases J.isPath_from_root_cases hx ((Graph.Walk.isPath_reverse q).mpr hq) with
    ⟨e₀, y, h₀, r, hr_eq, hy_ord, hr_path, hr_v, hr_e⟩ | ⟨s, hs, r, hr_eq, hr_path, hr_v, hr_e⟩
  · exact Or.inl ⟨e₀, y, h₀.symm, r.reverse, by simpa using congrArg Graph.Walk.reverse hr_eq,
      hy_ord, (Graph.Walk.isPath_reverse r).mpr hr_path, hvs hr_v, hes hr_e⟩
  · exact Or.inr ⟨s, hs, r.reverse,
      hr_eq.imp (fun h ↦ by simpa using congrArg Graph.Walk.reverse h)
        (fun h ↦ by simpa using congrArg Graph.Walk.reverse h),
      (Graph.Walk.isPath_reverse r).mpr hr_path, hvs hr_v, hes hr_e⟩

private lemma isPath_arm_append_ord {s x : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {arm : J.graph.Walk J.root s} (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    {w : J.graph.Walk s x} (hw_p : w.IsPath) (hw : ∀ u ∈ w.support, u ∈ J.ordVerts) :
    (arm.append w).IsPath := by
  obtain ⟨harm_path, harm_int, -⟩ := J.arm_props_of_eq hs harm
  rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
  have hbp := hw_p.support_nodup; rw [← w.cons_tail_support, List.nodup_cons] at hbp
  refine ⟨harm_path.support_nodup, hbp.2, fun u hu v hv huv ↦ ?_⟩; subst huv
  have hu_ord := hw u (List.mem_of_mem_tail hv)
  exact hu_ord.2 (Or.inr (harm_int u hu (fun h ↦ hu_ord.2 (Or.inl h)) (fun h ↦ hbp.1 (h ▸ hv))))

/-- Shortening the ordinary tail `w` of a positive input preserves the complete initial arm. -/
theorem isPath_arm_append_bypass [DecidableEq (α ⊕ ℕ)] {s x : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {arm : J.graph.Walk J.root s} (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    {w : J.graph.Walk s x} (hw : ∀ u ∈ w.support, u ∈ J.ordVerts) :
    (arm.append w.bypass).IsPath :=
  J.isPath_arm_append_ord hs harm w.bypass_isPath
    fun u hu ↦ hw u (w.support_bypass_subset_support hu)

/-- Shortening the ordinary prefix `w` of a positive return preserves the final reversed arm. -/
theorem isPath_bypass_append_arm_reverse [DecidableEq (α ⊕ ℕ)] {s x : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    {w : J.graph.Walk x s} (hw : ∀ u ∈ w.support, u ∈ J.ordVerts) :
    (w.bypass.append arm.reverse).IsPath := by
  rw [← Graph.Walk.isPath_reverse, Graph.Walk.reverse_append, Graph.Walk.reverse_reverse]
  exact J.isPath_arm_append_ord hs harm ((Graph.Walk.isPath_reverse _).mpr w.bypass_isPath)
    fun u hu ↦ hw u (w.support_bypass_subset_support (by
      rwa [Graph.Walk.support_reverse, List.mem_reverse] at hu))

end ArmedRootedGraph
end ArmedRootedGraph

section AmbientAuxAndAttachments
/-- Ambient exit-completeness invariant relating an auxiliary rooted multigraph
`J : ArmedRootedGraph V (Sym2 V)` to an interior real vertex set `C : Set V` of
`G : SimpleGraph V`. -/
structure IsAmbientAux {V : Type*} (G : SimpleGraph V) (J : ArmedRootedGraph V (Sym2 V))
    (C : Set V) : Prop where
  root_notMem_inl : J.root ∉ Sum.inl '' C
  ordVerts_eq : J.ordVerts = (Sum.inl '' C) ∪ J.armTargets
  armTargets_notMem : ∀ s, Sum.inl s ∈ J.armTargets → s ∉ C
  inl_edge_spec : ∀ e : Sym2 V, Sum.inl e ∈ E(J.graph) →
    (∃ x y : V, Sum.inl x ≠ J.root ∧ Sum.inl y ≠ J.root ∧
      J.graph.IsLink (Sum.inl e) (Sum.inl x) (Sum.inl y) ∧ G.Adj x y ∧ e = s(x, y)) ∨
    (∃ x ∈ C, J.graph.IsLink (Sum.inl e) (Sum.inl x) J.root ∧ ∃ y ∉ C, G.Adj x y ∧ e = s(x, y))
  exit_complete : ∀ x ∈ C, ∀ y : V, G.Adj x y →
    ((y ∈ C ∨ Sum.inl y ∈ J.armTargets) →
      J.graph.IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl y)) ∧
    (¬ (y ∈ C ∨ Sum.inl y ∈ J.armTargets) →
      J.graph.IsLink (Sum.inl s(x, y)) (Sum.inl x) J.root)

namespace IsAmbientAux
variable {V : Type*} {G : SimpleGraph V} {J : ArmedRootedGraph V (Sym2 V)} {C : Set V}
lemma link_inl_adj (hA : IsAmbientAux G J C) {e : Sym2 V} {x y : V}
    (h : J.graph.IsLink (Sum.inl e) (Sum.inl x) (Sum.inl y))
    (hx : Sum.inl x ∈ J.ordVerts) (hy : Sum.inl y ∈ J.ordVerts) : G.Adj x y ∧ e = s(x, y) := by
  rcases hA.inl_edge_spec e h.edge_mem with ⟨_, _, _, _, h', hadj, rfl⟩ | ⟨_, _, h', -⟩
  · rcases h.eq_and_eq_or_eq_and_eq h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [cases h1; cases h1] <;>
      cases h2 <;> [exact ⟨hadj, rfl⟩; exact ⟨hadj.symm, Sym2.eq_swap⟩]
  · rcases h.eq_and_eq_or_eq_and_eq h' with ⟨_, hr⟩ | ⟨hr, _⟩ <;>
      [exact (J.root_notMem_ordVerts (hr ▸ hy)).elim;
       exact (J.root_notMem_ordVerts (hr ▸ hx)).elim]
lemma root_link_attachment (hA : IsAmbientAux G J C) {e : Sym2 V} {u : V ⊕ ℕ}
    (h : J.graph.IsLink (Sum.inl e) u J.root) :
    ∃ x ∈ C, u = Sum.inl x ∧ ∃ y ∉ C, G.Adj x y ∧ e = s(x, y) ∧ ∀ y', e = s(x, y') → y' = y := by
  rcases hA.inl_edge_spec e h.edge_mem with ⟨_, _, hxr, hyr, h', -⟩ |
    ⟨x, hxC, h', y, hyC, hadj, he_eq⟩
  · rcases h.eq_and_eq_or_eq_and_eq h' with ⟨_, hr⟩ | ⟨_, hr⟩ <;>
      [exact (hyr hr.symm).elim; exact (hxr hr.symm).elim]
  · refine ⟨x, hxC, h.symm.right_unique h'.symm, y, hyC, hadj, he_eq, fun y' hy' ↦ ?_⟩
    rcases Sym2.eq_iff.mp (hy'.symm.trans he_eq) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hyC hxC).elim
private noncomputable def toRealWalkAux (hA : IsAmbientAux G J C) (a₀ : V) :
    ∀ {u v : V ⊕ ℕ} (r : J.graph.Walk u v), (∀ w ∈ r.support, w ∈ J.ordVerts) →
      (Graph.ofSimpleGraph G).Walk (u.elim id fun _ ↦ a₀) (v.elim id fun _ ↦ a₀)
  | _, _, .nil, _ => .nil
  | u, _, @Graph.Walk.cons _ _ _ _ w _ e he r', hr =>
    have hu := hr u (by simp); have hw := hr w (by simp)
    let e₀ := (J.ordEdges_eq_inl (J.ordEdges_of_isLink_ordVerts he hu hw)).choose
    have he₀ : e = Sum.inl e₀ :=
      (J.ordEdges_eq_inl (J.ordEdges_of_isLink_ordVerts he hu hw)).choose_spec
    have hlink :
        (Graph.ofSimpleGraph G).IsLink e₀ (u.elim id fun _ ↦ a₀) (w.elim id fun _ ↦ a₀) := by
      obtain ⟨x, hux⟩ := J.ordVerts_eq_inl hu; obtain ⟨y, hwy⟩ := J.ordVerts_eq_inl hw
      obtain ⟨hadj, heq⟩ := hA.link_inl_adj (by rwa [← he₀, ← hux, ← hwy]) (hux ▸ hu) (hwy ▸ hw)
      have hux' : (u.elim id fun _ ↦ a₀) = x := congrArg (Sum.elim id fun _ ↦ a₀) hux
      have hwy' : (w.elim id fun _ ↦ a₀) = y := congrArg (Sum.elim id fun _ ↦ a₀) hwy
      rw [hux', hwy', Graph.ofSimpleGraph_isLink]; exact ⟨heq, heq ▸ G.mem_edgeSet.mpr hadj⟩
    .cons e₀ hlink (hA.toRealWalkAux a₀ r' fun z hz ↦ hr z (by simp [hz]))
/-- Translate a walk in `J.ordVerts` between `Sum.inl a` and `Sum.inl b` into the exact
corresponding real walk in `Graph.ofSimpleGraph G`. -/
noncomputable def toRealWalk (hA : IsAmbientAux G J C) {a b : V}
    (r : J.graph.Walk (Sum.inl a) (Sum.inl b)) (hr : ∀ w ∈ r.support, w ∈ J.ordVerts) :
    (Graph.ofSimpleGraph G).Walk a b := hA.toRealWalkAux a r hr
private lemma toRealWalkAux_props (hA : IsAmbientAux G J C) (a₀ : V) {u v : V ⊕ ℕ}
    (r : J.graph.Walk u v) (hr : ∀ w ∈ r.support, w ∈ J.ordVerts) :
    (hA.toRealWalkAux a₀ r hr).support.map Sum.inl = r.support ∧
    (hA.toRealWalkAux a₀ r hr).edges.map Sum.inl = r.edges := by
  induction r with
  | @nil z => obtain ⟨x, rfl⟩ := J.ordVerts_eq_inl (hr z (by simp)); simp [toRealWalkAux]
  | @cons u w v e he r' ih =>
    have hu := hr u (by simp); have hw := hr w (by simp)
    obtain ⟨hsup, hed⟩ := ih fun z hz ↦ hr z (by simp [hz])
    have hux : Sum.inl (u.elim id fun _ ↦ a₀) = u := by
      obtain ⟨_, rfl⟩ := J.ordVerts_eq_inl hu; rfl
    have he₀ := (J.ordEdges_eq_inl (J.ordEdges_of_isLink_ordVerts he hu hw)).choose_spec
    simp only [toRealWalkAux, Graph.Walk.support_cons, Graph.Walk.edges_cons, List.map_cons,
      hsup, hed, hux, ← he₀, and_self]
lemma toRealWalk_support (hA : IsAmbientAux G J C) {a b : V}
    (r : J.graph.Walk (Sum.inl a) (Sum.inl b)) (hr : ∀ w ∈ r.support, w ∈ J.ordVerts) :
    (hA.toRealWalk r hr).support.map Sum.inl = r.support := (hA.toRealWalkAux_props a r hr).1
lemma toRealWalk_edges (hA : IsAmbientAux G J C) {a b : V}
    (r : J.graph.Walk (Sum.inl a) (Sum.inl b)) (hr : ∀ w ∈ r.support, w ∈ J.ordVerts) :
    (hA.toRealWalk r hr).edges.map Sum.inl = r.edges := (hA.toRealWalkAux_props a r hr).2
@[simp] lemma toRealWalk_length (hA : IsAmbientAux G J C) {a b : V}
    (r : J.graph.Walk (Sum.inl a) (Sum.inl b)) (hr : ∀ w ∈ r.support, w ∈ J.ordVerts) :
    (hA.toRealWalk r hr).length = r.length := by
  rw [← Graph.Walk.length_edges, ← Graph.Walk.length_edges r, ← hA.toRealWalk_edges r hr,
    List.length_map]
lemma toRealWalk_isPath (hA : IsAmbientAux G J C) {a b : V}
    (r : J.graph.Walk (Sum.inl a) (Sum.inl b)) (hr : ∀ w ∈ r.support, w ∈ J.ordVerts)
    (hp : r.IsPath) : (hA.toRealWalk r hr).IsPath := by
  rw [Graph.Walk.isPath_def, ← List.nodup_map_iff Sum.inl_injective, hA.toRealWalk_support r hr]
  exact hp.support_nodup

lemma toRealWalk_followsOrientation_of_agree (hA : IsAmbientAux G J C)
    {oJ : J.graph.Orientation} {oG : (Graph.ofSimpleGraph G).Orientation}
    (hagree : ∀ (e : Sym2 V) (he : Sum.inl e ∈ E(J.graph)) (x y : V),
      J.graph.IsLink (Sum.inl e) (Sum.inl x) (Sum.inl y) →
      (oJ.tail ⟨Sum.inl e, he⟩ : V ⊕ ℕ) = Sum.inl x →
      (oJ.head ⟨Sum.inl e, he⟩ : V ⊕ ℕ) = Sum.inl y →
      ∃ heG : e ∈ E(Graph.ofSimpleGraph G),
        (oG.tail ⟨e, heG⟩ : V) = x ∧ (oG.head ⟨e, heG⟩ : V) = y)
    {a b : V} (r : J.graph.Walk (Sum.inl a) (Sum.inl b))
    (hr : ∀ w ∈ r.support, w ∈ J.ordVerts) (hfo : r.FollowsOrientation oJ) :
    (hA.toRealWalk r hr).FollowsOrientation oG := by
  have haux : ∀ {u v : V ⊕ ℕ} (w : J.graph.Walk u v) (hw : ∀ z ∈ w.support, z ∈ J.ordVerts),
      w.FollowsOrientation oJ → (hA.toRealWalkAux a w hw).FollowsOrientation oG := by
    intro u v w hw hfw; induction w with
    | @nil z =>
      obtain ⟨_, rfl⟩ := J.ordVerts_eq_inl (hw z (by simp)); simp [IsAmbientAux.toRealWalkAux]
    | @cons u z v e he w' ih =>
      have hu := hw u (by simp); have hz := hw z (by simp)
      obtain ⟨x, rfl⟩ := J.ordVerts_eq_inl hu; obtain ⟨y, rfl⟩ := J.ordVerts_eq_inl hz
      have he₀_s := (J.ordEdges_eq_inl (J.ordEdges_of_isLink_ordVerts he hu hz)).choose_spec
      set e₀ := (J.ordEdges_eq_inl (J.ordEdges_of_isLink_ordVerts he hu hz)).choose
      have hfw' := (Graph.Walk.followsOrientation_cons he w').mp hfw
      have hl' : J.graph.IsLink (Sum.inl e₀) (Sum.inl x) (Sum.inl y) := he₀_s ▸ he
      obtain ⟨_, htG, hhG⟩ := hagree e₀ hl'.edge_mem x y hl'
        (by simpa [he₀_s] using hfw'.1) (by simpa [he₀_s] using hfw'.2.1)
      rw [IsAmbientAux.toRealWalkAux, Graph.Walk.followsOrientation_cons]
      exact ⟨htG, hhG, ih (fun m hm ↦ hw m (by simp [hm])) hfw'.2.2⟩
  exact haux r hr hfo
end IsAmbientAux
end AmbientAuxAndAttachments
end Papers.arxiv_2610_09648
