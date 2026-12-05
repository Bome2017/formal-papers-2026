module

public import PaperLib.Order.WellQuasiOrder.Higman
public import Papers.arxiv_2610_23478.W1RhoSlice

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Cube Collapse, Parity-Walk Graphs, and Encodings in `W_1[η]` (§5.3)

This module formalizes parts 1–2 and the encoding/WQO monotonicity layer of Proposition
`lem:limit-eta-HFB` of `arXiv:2610.23478`:

1. Cube collapse (`eta_algebra`: `x^3 ≈ y^3 = c`, `c * x = c`, `x + c = c`, `x + xy = c`) and
   collapse of words of length `≥ 3` or linear-quadratic overlaps inside `W_1[η]`.
2. Parity-walk graph closure (`WalkParity`, `OddWalk`, `etaEdge₀`, `etaEdge₀_def`) decomposing
   non-collapsed terms into linear vertices `L`, at most one complete looped component `etaLoop`,
   and complete bipartite components on `etaBipVerts`.
3. Canonical finite marked encodings `EtaEnc` (`EtaState × (Fin 6 → ℕ) × List (ℕ × ℕ)`),
   simultaneous injective slot renamings `etaSlotMap`, and monotonicity `etaToEq_mono`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Cube Collapse and Graph Normal Forms in `W_1[η]` -/

section EtaAlgebra

theorem eta_algebra {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2) :
    (∀ x y : T, x * x * x = y * y * y) ∧
    (∀ x y : T, (x * x * x) * y = x * x * x) ∧
    (∀ x y z : T, x * y * z = x * x * x) ∧
    (∀ x y : T, x + y * y * y = y * y * y) ∧
    (∀ x y z : T, x + x * y = z * z * z) := by
  obtain ⟨hcomm, hcub, hsq, hmix, habs, _⟩ := w1_laws_of_sat hW1
  have hpow := w1_derived_power hsq
  have he : ∀ x₁ x₂ x₃ x₄ : T, natLE (x₁ * x₄) (x₁ * x₂ + x₂ * x₃ + x₃ * x₄) := by
    rw [etaEq_def] at heta
    intro x₁ x₂ x₃ x₄
    have h := heta ![x₁, x₂, x₃, x₄]
    rw [natLE_iff, add_comm]
    simpa [add_assoc] using h.symm
  have hcube_idem : ∀ z : T, (z * z * z) * (z * z * z) = z * z * z := fun z ↦ by
    calc (z * z * z) * (z * z * z)
        = (z * z * z) * (z * z) * z := (mul_assoc _ _ _).symm
      _ = ((z * z * z) * z) * z * z := by rw [← mul_assoc (z * z * z) z z]
      _ = (z * z * z) * z * z := by nth_rw 1 [← hpow z]
      _ = (z * z * z) * z := by nth_rw 1 [← hpow z]
      _ = z * z * z := (hpow z).symm
  have hcube_le : ∀ x y : T, natLE (x * x * x) (y * y * y) := fun x y ↦ by
    let a := x * x * x
    let b := y * y * y
    have hab_le : natLE (a * b) b := by
      have h1 := habs y (y * y * a)
      rw [← mul_assoc, ← mul_assoc y y y, hcomm b a, add_comm] at h1
      exact natLE_iff.mpr h1
    have hinst := he a b b a
    rw [hcube_idem x, hcube_idem y, hcomm b a] at hinst
    have hrhs : a * b + b + a * b = b := by
      rw [add_assoc, add_comm b (a * b), ← add_assoc, add_self, natLE_iff.mp hab_le]
    rwa [hrhs] at hinst
  have hcube_eq : ∀ x y : T, x * x * x = y * y * y := fun x y ↦
    natLE_antisymm (hcube_le x y) (hcube_le y x)
  have hcmul : ∀ x y : T, (x * x * x) * y = x * x * x := fun x y ↦ by
    rw [hcube_eq x y, ← hpow y, ← hcube_eq x y]
  have hmul3 : ∀ x y z : T, x * y * z = x * x * x := fun x y z ↦ by
    rw [hcub x y z, mul_assoc (x * x * x) y z, hcmul x (y * z)]
  have htop : ∀ x y : T, x + y * y * y = y * y * y := fun x y ↦ by
    rw [hcube_eq y x]; exact natLE_iff.mp (w1_le_cube hsq x)
  have hmix_c : ∀ x y z : T, x + x * y = z * z * z := fun x y z ↦ by
    calc x + x * y = x + x * y + x * x * x * y := hmix x y
      _ = x + x * y + z * z * z := by rw [hcmul, hcube_eq x z]
      _ = x + (z * z * z + x * y) := by rw [add_assoc, add_comm (x * y)]
      _ = x + z * z * z := by rw [← hcube_eq x z, habs x y, hcube_eq x z]
      _ = z * z * z := htop x z
  exact ⟨hcube_eq, hcmul, hmul3, htop, hmix_c⟩

theorem eta_lift_three_le {T α : Type*} [AddIdempSemiring T]
    (hcube_eq : ∀ x y : T, x * x * x = y * y * y)
    (hmul3 : ∀ x y z : T, x * y * z = x * x * x)
    (v : α → T) {w : FreeSemigroup α} (hw : 3 ≤ w.length) (x : T) :
    FreeSemigroup.lift v w = x * x * x := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hw
  | ih2 a u _ =>
    induction u using FreeSemigroup.recOnMul with
    | ih1 _ => simp [FreeSemigroup.length] at hw
    | ih2 b r _ =>
      have hl : FreeSemigroup.lift v (FreeSemigroup.of a * (FreeSemigroup.of b * r)) =
          (v a * v b) * FreeSemigroup.lift v r := by
        rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, mul_assoc]
      rw [hl, hmul3, hcube_eq (v a) x]

end EtaAlgebra

/-! ### Parity Walks and Bipartite / Looped Decomposition -/

section EtaGraph

/-- Walk with Boolean parity tracking the length modulo 2 in relation `R`. -/
inductive WalkParity {α : Type*} (R : α → α → Prop) : Bool → α → α → Prop
  | refl (x : α) : WalkParity R false x x
  | step {b : Bool} {x y z : α} : R x y → WalkParity R b y z → WalkParity R (!b) x z

private inductive OddWalk {α : Type*} (R : α → α → Prop) : α → α → Prop
  | single {a b : α} : R a b → OddWalk R a b
  | extend {a b c d : α} : R a b → R b c → OddWalk R c d → OddWalk R a d

theorem walkParity_trans {α : Type*} {R : α → α → Prop} {b₁ b₂ : Bool} {x y z : α}
    (h₁ : WalkParity R b₁ x y) (h₂ : WalkParity R b₂ y z) :
    WalkParity R (xor b₁ b₂) x z := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hxy hyw ih =>
    have h := WalkParity.step hxy (ih h₂)
    simpa [Bool.not_xor] using h

theorem walkParity_symm {α : Type*} {R : α → α → Prop} (hsym : ∀ ⦃a b : α⦄, R a b → R b a)
    {b : Bool} {x y : α} (h : WalkParity R b x y) : WalkParity R b y x := by
  induction h with
  | refl a => exact WalkParity.refl a
  | @step b₀ a c d hac hcd ih =>
    have hca : WalkParity R true c a := WalkParity.step (hsym hac) (WalkParity.refl a)
    have hres := walkParity_trans ih hca
    simpa [Bool.xor_true] using hres

private lemma walkParity_to_oddWalk_aux {α : Type*} {R : α → α → Prop} {b : Bool} {x y : α}
    (h : WalkParity R b x y) :
    (b = true → OddWalk R x y) ∧ (b = false → x = y ∨ ∃ u, R x u ∧ OddWalk R u y) := by
  induction h with
  | refl _ => exact ⟨fun ht ↦ by contradiction, fun _ ↦ Or.inl rfl⟩
  | @step b₀ x y z hxy hyz ih =>
    cases b₀
    · refine ⟨fun _ ↦ ?_, fun hf ↦ by contradiction⟩
      rcases ih.2 rfl with rfl | ⟨u, hyu, huz⟩
      · exact OddWalk.single hxy
      · exact OddWalk.extend hxy hyu huz
    · exact ⟨fun ht ↦ by contradiction, fun _ ↦ Or.inr ⟨y, hxy, ih.1 rfl⟩⟩

private lemma oddWalk_of_walkParity_true {α : Type*} {R : α → α → Prop} {x y : α}
    (h : WalkParity R true x y) : OddWalk R x y :=
  (walkParity_to_oddWalk_aux h).1 rfl

private lemma eta_oddWalk_valid {T α : Type*} [AddIdempSemiring T]
    (_hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2)
    {R : α → α → Prop} (v : α → T) {bound : T}
    (hR : ∀ a b, R a b → natLE (v a * v b) bound)
    {x y : α} (h : OddWalk R x y) : natLE (v x * v y) bound := by
  have he : ∀ x₁ x₂ x₃ x₄ : T, natLE (x₁ * x₄) (x₁ * x₂ + x₂ * x₃ + x₃ * x₄) := by
    rw [etaEq_def] at heta
    intro x₁ x₂ x₃ x₄
    have h' := heta ![x₁, x₂, x₃, x₄]
    rw [natLE_iff, add_comm]
    simpa [add_assoc] using h'.symm
  induction h with
  | single hxy => exact hR _ _ hxy
  | extend hab hbc _ ih =>
    have hsum : natLE (v _ * v _ + v _ * v _ + v _ * v _) bound :=
      add_natLE_iff.mpr ⟨add_natLE_iff.mpr ⟨hR _ _ hab, hR _ _ hbc⟩, ih⟩
    exact natLE_trans (he _ _ _ _) hsum

/-- Graph adjacency on `Fin n` induced by length-2 words of `u`. -/
def etaEdge₀ {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (a b : Fin n) : Prop :=
  ∃ w ∈ u.wordSupport, w.length = 2 ∧ w.vars = {a, b}

theorem etaEdge₀_def {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (a b : Fin n) :
    etaEdge₀ u a b ↔ ∃ w ∈ u.wordSupport, w.length = 2 ∧ w.vars = {a, b} := Iff.rfl

theorem etaEdge₀_symm {n : ℕ} (u : addIdempSemiring.Term (Fin n)) :
    ∀ ⦃a b : Fin n⦄, etaEdge₀ u a b → etaEdge₀ u b a := by
  rintro a b ⟨w, hw, hw2, hwv⟩
  exact ⟨w, hw, hw2, hwv.trans (Finset.pair_comm a b)⟩

/-- Collapse predicate: `u` contains a word of length `≥ 3` or a linear variable in an edge. -/
def etaCollapse {n : ℕ} (u : addIdempSemiring.Term (Fin n)) : Prop :=
  (∃ w ∈ u.wordSupport, 3 ≤ w.length) ∨ (∃ x ∈ u.linearVars, ∃ y, etaEdge₀ u x y)

/-- Vertices of the quadratic graph `G(u)` (endpoints of length-2 words, including loops). -/
noncomputable def etaVerts {n : ℕ} (u : addIdempSemiring.Term (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ y, etaEdge₀ u x y

theorem etaVerts_mem_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    x ∈ etaVerts u ↔ ∃ y, etaEdge₀ u x y := by
  classical
  simp [etaVerts]

/-- Vertices lying on an odd-length walk back to themselves in `G(u)`. -/
noncomputable def etaLoop {n : ℕ} (u : addIdempSemiring.Term (Fin n)) : Finset (Fin n) := by
  classical
  exact (etaVerts u).filter fun x ↦ WalkParity (etaEdge₀ u) true x x

theorem etaLoop_mem_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    x ∈ etaLoop u ↔ x ∈ etaVerts u ∧ WalkParity (etaEdge₀ u) true x x := by
  classical
  simp [etaLoop]

/-- Vertices of `G(u)` lying in bipartite (non-odd-cycle) connected components. -/
noncomputable def etaBipVerts {n : ℕ} (u : addIdempSemiring.Term (Fin n)) :
    Finset (Fin n) := by
  classical
  exact etaVerts u \ etaLoop u

theorem etaBipVerts_def {n : ℕ} (u : addIdempSemiring.Term (Fin n)) :
    etaBipVerts u = etaVerts u \ etaLoop u := rfl

/-- Even-distance shore of the bipartite component of `x` in `G(u)`. -/
noncomputable def etaShore₀ {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact (etaBipVerts u).filter fun y ↦ WalkParity (etaEdge₀ u) false x y

theorem etaShore₀_mem_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x y : Fin n) :
    y ∈ etaShore₀ u x ↔ y ∈ etaBipVerts u ∧ WalkParity (etaEdge₀ u) false x y := by
  classical
  simp [etaShore₀]

/-- Odd-distance shore of the bipartite component of `x` in `G(u)`. -/
noncomputable def etaShore₁ {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact (etaBipVerts u).filter fun y ↦ WalkParity (etaEdge₀ u) true x y

theorem etaShore₁_mem_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x y : Fin n) :
    y ∈ etaShore₁ u x ↔ y ∈ etaBipVerts u ∧ WalkParity (etaEdge₀ u) true x y := by
  classical
  simp [etaShore₁]

/-- Bipartite connected component of `x` in `G(u)`. -/
noncomputable def etaComp {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    Finset (Fin n) :=
  etaShore₀ u x ∪ etaShore₁ u x

theorem etaComp_def {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    etaComp u x = etaShore₀ u x ∪ etaShore₁ u x := rfl

theorem etaEdge₀_lift_eq {T : Type*} [AddIdempSemiring T]
    (hcomm : ∀ a b : T, a * b = b * a) {n : ℕ} {u : addIdempSemiring.Term (Fin n)}
    (v : Fin n → T) {a b : Fin n} (h : etaEdge₀ u a b) :
    ∃ w ∈ u.wordSupport, FreeSemigroup.lift v w = v a * v b := by
  rcases h with ⟨w, hw, hw2, hwv⟩
  obtain ⟨c, d, rfl⟩ := word_length_two_cases w hw2
  have hwv' : ∀ x, x = c ∨ x = d ↔ x = a ∨ x = b := fun x ↦ by
    simpa [FreeSemigroup.vars_mul, FreeSemigroup.vars_of] using Finset.ext_iff.mp hwv x
  have ha := (hwv' a).mpr (Or.inl rfl)
  have hb := (hwv' b).mpr (Or.inr rfl)
  have hc := (hwv' c).mp (Or.inl rfl)
  have hd := (hwv' d).mp (Or.inr rfl)
  refine ⟨FreeSemigroup.of c * FreeSemigroup.of d, hw, ?_⟩
  rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · rcases hb with rfl | rfl <;> [rfl; exact hcomm _ _]
  · rfl
  · exact hcomm _ _
  · rcases ha with rfl | rfl <;> [rfl; exact hcomm _ _]

theorem eta_realize_collapse {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2)
    {n : ℕ} {u : addIdempSemiring.Term (Fin n)} (hu : etaCollapse u)
    (v : Fin n → T) (i₀ : Fin n) :
    u.realize v = v i₀ * v i₀ * v i₀ := by
  obtain ⟨hcomm, _, _, _, _⟩ := w1_laws_of_sat hW1
  obtain ⟨hcube_eq, _, hmul3, htop, hmix_c⟩ := eta_algebra hW1 heta
  refine natLE_antisymm ?_ ?_
  · rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
    intro w _
    rw [natLE_iff]
    exact htop (FreeSemigroup.lift v w) (v i₀)
  · rcases hu with ⟨w, hw, hw3⟩ | ⟨x, hxL, y, hxy⟩
    · have hle := natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v) hw
      rwa [eta_lift_three_le hcube_eq hmul3 v hw3 (v i₀),
        ← realize_eq_finsetSum_wordSupport] at hle
    · have hxw : FreeSemigroup.of x ∈ u.wordSupport :=
        (Term.mem_linearVars_iff_of_mem_wordSupport u x).mp hxL
      have hle_x : natLE (v x) (u.realize v) := by
        rw [realize_eq_finsetSum_wordSupport]
        simpa using natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v) hxw
      obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq hcomm v hxy
      have hle_xy : natLE (v x * v y) (u.realize v) := by
        rw [realize_eq_finsetSum_wordSupport, ← hwv]
        exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v) hw
      have hsum_le := add_natLE_iff.mpr ⟨hle_x, hle_xy⟩
      rwa [hmix_c (v x) (v y) (v i₀)] at hsum_le

theorem etaLoop_of_walk {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {b : Bool} {x y : Fin n}
    (hx : x ∈ etaVerts u) (hxy : WalkParity (etaEdge₀ u) b x y) (hy : y ∈ etaLoop u) :
    x ∈ etaLoop u := by
  classical
  have hy_loop : WalkParity (etaEdge₀ u) true y y := (Finset.mem_filter.mp hy).2
  have hyx := walkParity_symm (etaEdge₀_symm u) hxy
  have hxx : WalkParity (etaEdge₀ u) true x x := by
    have h1 := walkParity_trans hxy (walkParity_trans hy_loop hyx)
    cases b <;> simpa using h1
  exact Finset.mem_filter.mpr ⟨hx, hxx⟩

theorem etaVerts_of_edge {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {a b : Fin n}
    (h : etaEdge₀ u a b) : a ∈ etaVerts u ∧ b ∈ etaVerts u := by
  classical
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, h⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, etaEdge₀_symm u h⟩⟩

theorem etaBipVerts_mem_iff {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {x : Fin n} :
    x ∈ etaBipVerts u ↔ x ∈ etaVerts u ∧ ¬ WalkParity (etaEdge₀ u) true x x := by
  classical
  rw [etaBipVerts, Finset.mem_sdiff, etaLoop_mem_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hp ↦ h2 ⟨h1, hp⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hp⟩ ↦ h2 hp⟩⟩

theorem etaShore₀_mem_self {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {x : Fin n}
    (hx : x ∈ etaBipVerts u) : x ∈ etaShore₀ u x := by
  classical
  exact Finset.mem_filter.mpr ⟨hx, WalkParity.refl x⟩

theorem etaShore₁_nonempty {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {x : Fin n}
    (hx : x ∈ etaBipVerts u) : (etaShore₁ u x).Nonempty := by
  classical
  obtain ⟨hxV, hnx⟩ := etaBipVerts_mem_iff.mp hx
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hxV).2
  have hyV := (etaVerts_of_edge hy).2
  have hny : y ∉ etaLoop u := fun hyL ↦
    hnx ((Finset.mem_filter.mp (etaLoop_of_walk hxV
      (WalkParity.step hy (WalkParity.refl y)) hyL)).2)
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyV, hny⟩,
    WalkParity.step hy (WalkParity.refl y)⟩⟩

theorem etaShore₀_disjoint_etaShore₁ {n : ℕ} {u : addIdempSemiring.Term (Fin n)}
    {x : Fin n} (hx : x ∈ etaBipVerts u) : Disjoint (etaShore₀ u x) (etaShore₁ u x) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz0 hz1
  have hx_nl := (etaBipVerts_mem_iff.mp hx).2
  have hw0 := (Finset.mem_filter.mp hz0).2
  have hw1 := (Finset.mem_filter.mp hz1).2
  have hxx := walkParity_trans hw0 (walkParity_symm (etaEdge₀_symm u) hw1)
  exact hx_nl (by simpa using hxx)

theorem etaShore₀_subset_bip {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    etaShore₀ u x ⊆ etaBipVerts u := by
  classical
  exact Finset.filter_subset _ _

theorem etaShore₁_subset_bip {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    etaShore₁ u x ⊆ etaBipVerts u := by
  classical
  exact Finset.filter_subset _ _

theorem etaComp_subset_bip {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (x : Fin n) :
    etaComp u x ⊆ etaBipVerts u :=
  Finset.union_subset (etaShore₀_subset_bip u x) (etaShore₁_subset_bip u x)

theorem etaComp_mem_self {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {x : Fin n}
    (hx : x ∈ etaBipVerts u) : x ∈ etaComp u x :=
  Finset.mem_union_left _ (etaShore₀_mem_self hx)

theorem etaComp_eq_of_mem {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {x y : Fin n}
    (hy : y ∈ etaComp u x) :
    etaComp u y = etaComp u x ∧
      ((y ∈ etaShore₀ u x ∧ etaShore₀ u y = etaShore₀ u x ∧ etaShore₁ u y = etaShore₁ u x) ∨
       (y ∈ etaShore₁ u x ∧ etaShore₀ u y = etaShore₁ u x ∧ etaShore₁ u y = etaShore₀ u x)) := by
  classical
  rcases Finset.mem_union.mp hy with hy0 | hy1
  · have hwxy : WalkParity (etaEdge₀ u) false x y := (Finset.mem_filter.mp hy0).2
    have hwyx := walkParity_symm (etaEdge₀_symm u) hwxy
    have h0 : etaShore₀ u y = etaShore₀ u x := Finset.ext fun z ↦ by
      simp only [etaShore₀, Finset.mem_filter]
      exact and_congr Iff.rfl ⟨fun h ↦ by simpa using walkParity_trans hwxy h,
        fun h ↦ by simpa using walkParity_trans hwyx h⟩
    have h1 : etaShore₁ u y = etaShore₁ u x := Finset.ext fun z ↦ by
      simp only [etaShore₁, Finset.mem_filter]
      exact and_congr Iff.rfl ⟨fun h ↦ by simpa using walkParity_trans hwxy h,
        fun h ↦ by simpa using walkParity_trans hwyx h⟩
    exact ⟨by simp [etaComp, h0, h1], Or.inl ⟨hy0, h0, h1⟩⟩
  · have hwxy : WalkParity (etaEdge₀ u) true x y := (Finset.mem_filter.mp hy1).2
    have hwyx := walkParity_symm (etaEdge₀_symm u) hwxy
    have h0 : etaShore₀ u y = etaShore₁ u x := Finset.ext fun z ↦ by
      simp only [etaShore₀, etaShore₁, Finset.mem_filter]
      exact and_congr Iff.rfl ⟨fun h ↦ by simpa using walkParity_trans hwxy h,
        fun h ↦ by simpa using walkParity_trans hwyx h⟩
    have h1 : etaShore₁ u y = etaShore₀ u x := Finset.ext fun z ↦ by
      simp only [etaShore₀, etaShore₁, Finset.mem_filter]
      exact and_congr Iff.rfl ⟨fun h ↦ by simpa using walkParity_trans hwxy h,
        fun h ↦ by simpa using walkParity_trans hwyx h⟩
    exact ⟨by simp [etaComp, h0, h1, Finset.union_comm], Or.inr ⟨hy1, h0, h1⟩⟩

theorem etaComp_disjoint_of_ne {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {x y : Fin n}
    (_hx : x ∈ etaBipVerts u) (_hy : y ∈ etaBipVerts u) (hne : etaComp u x ≠ etaComp u y) :
    Disjoint (etaComp u x) (etaComp u y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  apply hne
  exact ((etaComp_eq_of_mem hzx).1.symm).trans (etaComp_eq_of_mem hzy).1

theorem etaBip_walkParity_true_of_shores {n : ℕ} {u : addIdempSemiring.Term (Fin n)}
    {x a b : Fin n} (ha : a ∈ etaShore₀ u x) (hb : b ∈ etaShore₁ u x) :
    WalkParity (etaEdge₀ u) true a b := by
  classical
  have hwa := walkParity_symm (etaEdge₀_symm u) (Finset.mem_filter.mp ha).2
  have hwb := (Finset.mem_filter.mp hb).2
  simpa using walkParity_trans hwa hwb

theorem eta_realize_noncollapse_natLE_iff {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2)
    {n : ℕ} {u : addIdempSemiring.Term (Fin n)} (hnc : ¬ etaCollapse u)
    (v : Fin n → T) {bound : T} :
    natLE (u.realize v) bound ↔
      (∀ x ∈ u.linearVars, natLE (v x) bound) ∧
      (∀ x ∈ etaLoop u, ∀ y ∈ etaLoop u, natLE (v x * v y) bound) ∧
      (∀ x ∈ etaBipVerts u, ∀ y ∈ etaBipVerts u,
        WalkParity (etaEdge₀ u) true x y → natLE (v x * v y) bound) := by
  classical
  obtain ⟨hcomm, _, _, _, _, hquad⟩ := w1_laws_of_sat hW1
  constructor
  · intro hb
    have hEdge : ∀ a b : Fin n, etaEdge₀ u a b → natLE (v a * v b) bound := by
      intro a b hab
      obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq hcomm v hab
      rw [← hwv]
      refine natLE_trans ?_ hb
      rw [realize_eq_finsetSum_wordSupport]
      exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v) hw
    refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x _ y _ hxy ↦ ?_⟩
    · have hxw : FreeSemigroup.of x ∈ u.wordSupport :=
        (Term.mem_linearVars_iff_of_mem_wordSupport u x).mp hx
      refine natLE_trans ?_ hb
      rw [realize_eq_finsetSum_wordSupport]
      simpa using natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v) hxw
    · have hxx := eta_oddWalk_valid hW1 heta v hEdge
        (oddWalk_of_walkParity_true (Finset.mem_filter.mp hx).2)
      have hyy := eta_oddWalk_valid hW1 heta v hEdge
        (oddWalk_of_walkParity_true (Finset.mem_filter.mp hy).2)
      have hsq : natLE (v x * v y) (v x * v x + v y * v y) := by
        rw [natLE_iff, add_comm]; exact (hquad (v x) (v y)).symm
      exact natLE_trans hsq (add_natLE_iff.mpr ⟨hxx, hyy⟩)
    · exact eta_oddWalk_valid hW1 heta v hEdge (oddWalk_of_walkParity_true hxy)
  · rintro ⟨hL, hLoop, hBip⟩
    rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
    intro w hw
    have hw_le2 : w.length ≤ 2 := by
      by_contra hlt
      exact hnc (Or.inl ⟨w, hw, by omega⟩)
    have hw1 : 1 ≤ w.length := by
      rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
    rcases Nat.lt_or_eq_of_le hw_le2 with hlt2 | hlen2
    · have hlen1 : w.length = 1 := by omega
      rw [word_length_one_eq w hlen1, FreeSemigroup.lift_of]
      exact hL w.head ((Term.mem_linearVars_iff_of_mem_wordSupport u w.head).mpr
        (word_length_one_eq w hlen1 ▸ hw))
    · obtain ⟨a, b, rfl⟩ := word_length_two_cases w hlen2
      have hab : etaEdge₀ u a b := ⟨FreeSemigroup.of a * FreeSemigroup.of b, hw, hlen2,
        by simp [FreeSemigroup.vars_mul]⟩
      obtain ⟨haV, hbV⟩ := etaVerts_of_edge hab
      have hwa : WalkParity (etaEdge₀ u) true a b := WalkParity.step hab (WalkParity.refl b)
      have hwb : WalkParity (etaEdge₀ u) true b a := WalkParity.step (etaEdge₀_symm u hab)
        (WalkParity.refl a)
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
      by_cases haL : a ∈ etaLoop u
      · exact hLoop a haL b (etaLoop_of_walk hbV hwb haL)
      · have hbL : b ∉ etaLoop u := fun hbL' ↦ haL (etaLoop_of_walk haV hwa hbL')
        exact hBip a (Finset.mem_sdiff.mpr ⟨haV, haL⟩) b (Finset.mem_sdiff.mpr ⟨hbV, hbL⟩) hwa

end EtaGraph

/-! ### Canonical Encodings `EtaEnc`, Slot Renamings, and Monotonicity -/

section EtaEncoding

/-- Query kind on the left-hand side of a non-collapsing `η`-absorption identity. -/
inductive EtaQueryKind : Type
  | lin | sq | prod | cube
  deriving DecidableEq

/-- Role of a marked variable in the graph `G(u)`. -/
inductive MarkPos : Type
  | absent | lin | loop | bip1A | bip1B | bip2A
  deriving DecidableEq

/-- Finite invariant state of a canonical `η`-identity encoding. -/
structure EtaState : Type where
  /-- Query kind (`lin`, `sq`, `prod`, or `cube`). -/
  kind : EtaQueryKind
  /-- Position of the first marked variable. -/
  pos1 : MarkPos
  /-- Position of the second marked variable (if `kind = .prod`). -/
  pos2 : MarkPos
  /-- Whether `G(u)` has at least one odd-cycle/loop vertex. -/
  hasLoop : Bool
  deriving DecidableEq

instance instFintypeEtaQueryKind : Fintype EtaQueryKind :=
  ⟨{.lin, .sq, .prod, .cube}, fun x ↦ by cases x <;> simp⟩

instance instFintypeMarkPos : Fintype MarkPos :=
  ⟨{.absent, .lin, .loop, .bip1A, .bip1B, .bip2A}, fun x ↦ by cases x <;> simp⟩

instance instFintypeEtaState : Fintype EtaState :=
  Fintype.ofEquiv (EtaQueryKind × MarkPos × MarkPos × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun s ↦ (s.kind, s.pos1, s.pos2, s.hasLoop)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Six unmarked cardinality parameters `(lin, loop, bip1A, bip1B, bip2A, bip2B)`. -/
abbrev EtaVec := Fin 6 → ℕ
/-- Shore-size pair `(shore₀.card, shore₁.card)` for an unmarked bipartite component. -/
abbrev EtaBip := ℕ × ℕ
/-- Raw triple `(state, counts, unmarkedBipartiteList)` before validity check. -/
abbrev EtaRaw := EtaState × EtaVec × List EtaBip

/-- Validity invariant ensuring nonemptiness and well-formedness of `EtaRaw`. -/
def EtaValid (r : EtaRaw) : Prop :=
  (r.1.kind = .cube → r.1.pos1 = .absent ∧ r.1.pos2 = .absent) ∧
  ((r.1.kind = .lin ∨ r.1.kind = .sq) → r.1.pos2 = .absent) ∧
  (r.1.pos1 ≠ .bip1A → r.1.pos2 ≠ .bip1A ∧ r.1.pos2 ≠ .bip1B ∧ r.2.1 2 = 0 ∧ r.2.1 3 = 0) ∧
  (r.1.pos1 = .bip1A → 0 < r.2.1 3 + (if r.1.pos2 = .bip1B then 1 else 0)) ∧
  (r.1.pos2 ≠ .bip2A → r.2.1 4 = 0 ∧ r.2.1 5 = 0) ∧
  (r.1.pos2 = .bip2A → 0 < r.2.1 5) ∧
  (r.1.hasLoop = false → r.2.1 1 = 0 ∧ r.1.pos1 ≠ .loop ∧ r.1.pos2 ≠ .loop) ∧
  (r.1.hasLoop = true →
    0 < r.2.1 1 + (if r.1.pos1 = .loop then 1 else 0) + (if r.1.pos2 = .loop then 1 else 0)) ∧
  (∀ p ∈ r.2.2, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
  (0 < r.2.1 0 ∨ r.1.pos1 = .lin ∨ r.1.pos2 = .lin ∨ r.1.hasLoop = true ∨
    r.1.pos1 = .bip1A ∨ r.1.pos2 = .bip2A ∨ r.2.2 ≠ [])

/-- Well-formed canonical `η`-encoding. -/
abbrev EtaEnc := { r : EtaRaw // EtaValid r }

/-- Higman product-subword order on raw `η`-encodings. -/
def etaRel (a b : EtaRaw) : Prop :=
  a.1 = b.1 ∧ a.2.1 ≤ b.2.1 ∧ Order.DominatedSubword (· ≤ · : EtaBip → EtaBip → Prop) a.2.2 b.2.2

/-- Canonical variable slot type associated with a raw `η`-encoding `r`. -/
inductive EtaSlot (r : EtaRaw) : Type
  | mark1
  | mark2
  | lin (i : Fin (r.2.1 0))
  | loop (i : Fin (r.2.1 1))
  | bip1A (i : Fin (r.2.1 2))
  | bip1B (i : Fin (r.2.1 3))
  | bip2A (i : Fin (r.2.1 4))
  | bip2B (i : Fin (r.2.1 5))
  | unmA (k : Fin r.2.2.length) (i : Fin (r.2.2.get k).1)
  | unmB (k : Fin r.2.2.length) (i : Fin (r.2.2.get k).2)
  deriving DecidableEq

/-- Whether slot `s` is actually used in the query term `etaLhsTerm r`. -/
def EtaSlot.used {r : EtaRaw} : EtaSlot r → Bool
  | .mark1 => decide (r.1.kind ≠ .cube)
  | .mark2 => decide (r.1.kind = .prod)
  | _ => true

theorem EtaSlot.used_mark1 {r : EtaRaw} :
    (EtaSlot.mark1 (r := r)).used = decide (r.1.kind ≠ .cube) := rfl

theorem EtaSlot.used_mark2 {r : EtaRaw} :
    (EtaSlot.mark2 (r := r)).used = decide (r.1.kind = .prod) := rfl

/-- Flat sum type isomorphic to `EtaSlot r` used for `Fintype` derivation. -/
abbrev EtaSlotFlat (r : EtaRaw) :=
  Unit ⊕ Unit ⊕ Fin (r.2.1 0) ⊕ Fin (r.2.1 1) ⊕ Fin (r.2.1 2) ⊕ Fin (r.2.1 3) ⊕
    Fin (r.2.1 4) ⊕ Fin (r.2.1 5) ⊕ (Σ k : Fin r.2.2.length, Fin (r.2.2.get k).1) ⊕
    (Σ k : Fin r.2.2.length, Fin (r.2.2.get k).2)

/-- Explicit equivalence `EtaSlotFlat r ≃ EtaSlot r`. -/
def etaSlotEquivFlat (r : EtaRaw) : EtaSlotFlat r ≃ EtaSlot r where
  toFun
    | .inl () => .mark1
    | .inr (.inl ()) => .mark2
    | .inr (.inr (.inl i)) => .lin i
    | .inr (.inr (.inr (.inl i))) => .loop i
    | .inr (.inr (.inr (.inr (.inl i)))) => .bip1A i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .bip1B i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => .bip2A i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) => .bip2B i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) => .unmA p.1 p.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))) => .unmB p.1 p.2
  invFun
    | .mark1 => .inl ()
    | .mark2 => .inr (.inl ())
    | .lin i => .inr (.inr (.inl i))
    | .loop i => .inr (.inr (.inr (.inl i)))
    | .bip1A i => .inr (.inr (.inr (.inr (.inl i))))
    | .bip1B i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .bip2A i => .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
    | .bip2B i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))
    | .unmA k i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, i⟩))))))))
    | .unmB k i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k, i⟩))))))))
  left_inv x := by
    rcases x with u | u | i | i | i | i | i | i | ⟨k, i⟩ | ⟨k, i⟩ <;> (try cases u) <;> rfl
  right_inv s := by cases s <;> rfl

instance instFintypeEtaSlot (r : EtaRaw) : Fintype (EtaSlot r) :=
  Fintype.ofEquiv (EtaSlotFlat r) (etaSlotEquivFlat r)

/-- Numbering equivalence between `EtaSlot r` and `Fin (Fintype.card (EtaSlot r))`. -/
noncomputable def etaEquiv (r : EtaRaw) :
    EtaSlot r ≃ Fin (Fintype.card (EtaSlot r)) :=
  Fintype.equivFin (EtaSlot r)

/-- Linear variable slots in `EtaSlot r`. -/
def etaLinSlots (r : EtaRaw) : Finset (EtaSlot r) :=
  (if r.1.pos1 = .lin then {.mark1} else ∅) ∪
    (if r.1.pos2 = .lin then {.mark2} else ∅) ∪
    (Finset.univ : Finset (Fin (r.2.1 0))).image .lin

theorem etaLinSlots_def (r : EtaRaw) :
    etaLinSlots r = (if r.1.pos1 = .lin then {.mark1} else ∅) ∪
      (if r.1.pos2 = .lin then {.mark2} else ∅) ∪
      (Finset.univ : Finset (Fin (r.2.1 0))).image .lin := rfl

/-- Loop/odd-cycle variable slots in `EtaSlot r`. -/
def etaLoopSlots (r : EtaRaw) : Finset (EtaSlot r) :=
  (if r.1.pos1 = .loop then {.mark1} else ∅) ∪
    (if r.1.pos2 = .loop then {.mark2} else ∅) ∪
    (Finset.univ : Finset (Fin (r.2.1 1))).image .loop

theorem etaLoopSlots_def (r : EtaRaw) :
    etaLoopSlots r = (if r.1.pos1 = .loop then {.mark1} else ∅) ∪
      (if r.1.pos2 = .loop then {.mark2} else ∅) ∪
      (Finset.univ : Finset (Fin (r.2.1 1))).image .loop := rfl

/-- First bipartite shore-0 variable slots in `EtaSlot r`. -/
def etaBip1ASlots (r : EtaRaw) : Finset (EtaSlot r) :=
  (if r.1.pos1 = .bip1A then {.mark1} else ∅) ∪
    (if r.1.pos2 = .bip1A then {.mark2} else ∅) ∪
    (Finset.univ : Finset (Fin (r.2.1 2))).image .bip1A

theorem etaBip1ASlots_def (r : EtaRaw) :
    etaBip1ASlots r = (if r.1.pos1 = .bip1A then {.mark1} else ∅) ∪
      (if r.1.pos2 = .bip1A then {.mark2} else ∅) ∪
      (Finset.univ : Finset (Fin (r.2.1 2))).image .bip1A := rfl

/-- First bipartite shore-1 variable slots in `EtaSlot r`. -/
def etaBip1BSlots (r : EtaRaw) : Finset (EtaSlot r) :=
  (if r.1.pos2 = .bip1B then {.mark2} else ∅) ∪
    (Finset.univ : Finset (Fin (r.2.1 3))).image .bip1B

theorem etaBip1BSlots_def (r : EtaRaw) :
    etaBip1BSlots r = (if r.1.pos2 = .bip1B then {.mark2} else ∅) ∪
      (Finset.univ : Finset (Fin (r.2.1 3))).image .bip1B := rfl

/-- Second bipartite shore-0 variable slots in `EtaSlot r`. -/
def etaBip2ASlots (r : EtaRaw) : Finset (EtaSlot r) :=
  (if r.1.pos2 = .bip2A then {.mark2} else ∅) ∪
    (Finset.univ : Finset (Fin (r.2.1 4))).image .bip2A

theorem etaBip2ASlots_def (r : EtaRaw) :
    etaBip2ASlots r = (if r.1.pos2 = .bip2A then {.mark2} else ∅) ∪
      (Finset.univ : Finset (Fin (r.2.1 4))).image .bip2A := rfl

/-- Second bipartite shore-1 variable slots in `EtaSlot r`. -/
def etaBip2BSlots (r : EtaRaw) : Finset (EtaSlot r) :=
  (Finset.univ : Finset (Fin (r.2.1 5))).image .bip2B

theorem etaBip2BSlots_def (r : EtaRaw) :
    etaBip2BSlots r = (Finset.univ : Finset (Fin (r.2.1 5))).image .bip2B := rfl

/-- Single-letter word corresponding to an `EtaSlot r`. -/
noncomputable def etaVar (r : EtaRaw) (s : EtaSlot r) :
    FreeSemigroup (Fin (Fintype.card (EtaSlot r))) :=
  FreeSemigroup.of (etaEquiv r s)

/-- Two-letter word corresponding to a pair of `EtaSlot r`. -/
noncomputable def etaWord (r : EtaRaw) (s₁ s₂ : EtaSlot r) :
    FreeSemigroup (Fin (Fintype.card (EtaSlot r))) :=
  FreeSemigroup.of (etaEquiv r s₁) * FreeSemigroup.of (etaEquiv r s₂)

/-- Monomial set of the canonical `η`-identity right-hand side for `r`. -/
noncomputable def etaRhsWords (r : EtaRaw) :
    Finset (FreeSemigroup (Fin (Fintype.card (EtaSlot r)))) :=
  (etaLinSlots r).image (etaVar r) ∪
  ((etaLoopSlots r) ×ˢ (etaLoopSlots r)).image (fun p ↦ etaWord r p.1 p.2) ∪
  ((etaBip1ASlots r) ×ˢ (etaBip1BSlots r)).image (fun p ↦ etaWord r p.1 p.2) ∪
  ((etaBip2ASlots r) ×ˢ (etaBip2BSlots r)).image (fun p ↦ etaWord r p.1 p.2) ∪
  (Finset.univ : Finset (Fin r.2.2.length)).biUnion fun k ↦
    ((Finset.univ : Finset (Fin (r.2.2.get k).1)) ×ˢ
      (Finset.univ : Finset (Fin (r.2.2.get k).2))).image
      fun p ↦ etaWord r (.unmA k p.1) (.unmB k p.2)

lemma etaRhsWords_nonempty (c : EtaEnc) : (etaRhsWords c.1).Nonempty := by
  have hc := c.2
  rcases hc.2.2.2.2.2.2.2.2.2 with h0 | hp1 | hp2 | hlp | hb1 | hb2 | hunm
  · refine ⟨etaVar c.1 (.lin ⟨0, h0⟩), ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨.lin ⟨0, h0⟩, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩)))
  · refine ⟨etaVar c.1 .mark1, ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨.mark1,
      Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hp1])), rfl⟩)))
  · refine ⟨etaVar c.1 .mark2, ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨.mark2,
      Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hp2])), rfl⟩)))
  · obtain ⟨s, hs⟩ : (etaLoopSlots c.1).Nonempty := by
      have hpos := hc.2.2.2.2.2.2.2.1 hlp
      by_cases h1 : 0 < c.1.2.1 1
      · exact ⟨.loop ⟨0, h1⟩, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · by_cases h1m : c.1.1.pos1 = .loop
        · exact ⟨.mark1, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h1m]))⟩
        · have h2m : c.1.1.pos2 = .loop := by
            by_contra h2n; simp [h1, h1m, h2n] at hpos
          exact ⟨.mark2, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h2m]))⟩
    refine ⟨etaWord c.1 s s, ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(s, s), ⟨hs, hs⟩, rfl⟩)))
  · have hpos := hc.2.2.2.1 hb1
    obtain ⟨s₂, hs₂⟩ : (etaBip1BSlots c.1).Nonempty := by
      by_cases h3 : 0 < c.1.2.1 3
      · exact ⟨.bip1B ⟨0, h3⟩, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · have h2m : c.1.1.pos2 = .bip1B := by by_contra h2n; simp [h3, h2n] at hpos
        exact ⟨.mark2, Finset.mem_union_left _ (by simp [h2m])⟩
    have hs₁ : .mark1 ∈ etaBip1ASlots c.1 :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hb1]))
    refine ⟨etaWord c.1 .mark1 s₂, ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl (Or.inl (Or.inr ⟨(.mark1, s₂), ⟨hs₁, hs₂⟩, rfl⟩))
  · have h5 := hc.2.2.2.2.2.1 hb2
    have hs₁ : .mark2 ∈ etaBip2ASlots c.1 := Finset.mem_union_left _ (by simp [hb2])
    have hs₂ : .bip2B ⟨0, h5⟩ ∈ etaBip2BSlots c.1 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨etaWord c.1 .mark2 (.bip2B ⟨0, h5⟩), ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl (Or.inr ⟨(.mark2, .bip2B ⟨0, h5⟩), ⟨hs₁, hs₂⟩, rfl⟩)
  · have hlen : 0 < c.1.2.2.length := List.length_pos_iff_ne_nil.mpr hunm
    let k : Fin c.1.2.2.length := ⟨0, hlen⟩
    have hmem := hc.2.2.2.2.2.2.2.2.1 (c.1.2.2.get k) (List.get_mem _ k)
    refine ⟨etaWord c.1 (.unmA k ⟨0, hmem.1⟩) (.unmB k ⟨0, hmem.2⟩), ?_⟩
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨k, Finset.mem_univ _, (⟨0, hmem.1⟩, ⟨0, hmem.2⟩),
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩

/-- Canonical right-hand side term associated with encoding `c : EtaEnc`. -/
noncomputable def etaRhsTerm (c : EtaEnc) :
    addIdempSemiring.Term (Fin (Fintype.card (EtaSlot c.1))) :=
  finsetToTerm (etaRhsWords c.1) (etaRhsWords_nonempty c)

/-- Query left-hand side term associated with raw encoding `r : EtaRaw`. -/
noncomputable def etaLhsTerm (r : EtaRaw) :
    addIdempSemiring.Term (Fin (Fintype.card (EtaSlot r))) :=
  match r.1.kind with
  | .lin => .var (etaEquiv r .mark1)
  | .sq => mulTerm (.var (etaEquiv r .mark1)) (.var (etaEquiv r .mark1))
  | .prod => mulTerm (.var (etaEquiv r .mark1)) (.var (etaEquiv r .mark2))
  | .cube => powSuccTerm (.var (etaEquiv r .mark1)) 2

theorem etaLhsTerm_lin {r : EtaRaw} (h : r.1.kind = .lin) :
    etaLhsTerm r = .var (etaEquiv r .mark1) := by simp [etaLhsTerm, h]

theorem etaLhsTerm_sq {r : EtaRaw} (h : r.1.kind = .sq) :
    etaLhsTerm r = mulTerm (.var (etaEquiv r .mark1)) (.var (etaEquiv r .mark1)) := by
  simp [etaLhsTerm, h]

theorem etaLhsTerm_prod {r : EtaRaw} (h : r.1.kind = .prod) :
    etaLhsTerm r = mulTerm (.var (etaEquiv r .mark1)) (.var (etaEquiv r .mark2)) := by
  simp [etaLhsTerm, h]

theorem etaLhsTerm_cube {r : EtaRaw} (h : r.1.kind = .cube) :
    etaLhsTerm r = powSuccTerm (.var (etaEquiv r .mark1)) 2 := by
  simp [etaLhsTerm, h]

/-- Canonical finitary absorption identity `etaLhsTerm + etaRhsTerm ≈ etaRhsTerm` for `c`. -/
noncomputable def etaToEq (c : EtaEnc) : addIdempSemiring.FinEquation :=
  ⟨Fintype.card (EtaSlot c.1), addTerm (etaLhsTerm c.1) (etaRhsTerm c), etaRhsTerm c⟩

theorem etaToEq_def (c : EtaEnc) :
    etaToEq c = ⟨Fintype.card (EtaSlot c.1), addTerm (etaLhsTerm c.1) (etaRhsTerm c),
      etaRhsTerm c⟩ := rfl

theorem etaRhsTerm_realize {S : Type*} [AddIdempSemiring S] (c : EtaEnc)
    (v : EtaSlot c.1 → S) {b : S} :
    natLE ((etaRhsTerm c).realize (v ∘ (etaEquiv c.1).symm)) b ↔
      (∀ s ∈ etaLinSlots c.1, natLE (v s) b) ∧
      (∀ s₁ ∈ etaLoopSlots c.1, ∀ s₂ ∈ etaLoopSlots c.1, natLE (v s₁ * v s₂) b) ∧
      (∀ s₁ ∈ etaBip1ASlots c.1, ∀ s₂ ∈ etaBip1BSlots c.1, natLE (v s₁ * v s₂) b) ∧
      (∀ s₁ ∈ etaBip2ASlots c.1, ∀ s₂ ∈ etaBip2BSlots c.1, natLE (v s₁ * v s₂) b) ∧
      (∀ (k : Fin c.1.2.2.length) (i : Fin (c.1.2.2.get k).1) (j : Fin (c.1.2.2.get k).2),
        natLE (v (.unmA k i) * v (.unmB k j)) b) := by
  rw [etaRhsTerm, realize_finsetToTerm, finsetSum_natLE_iff]
  have hvar : ∀ s : EtaSlot c.1,
      FreeSemigroup.lift (v ∘ (etaEquiv c.1).symm) (etaVar c.1 s) = v s := fun s ↦ by
    simp [etaVar]
  have hword : ∀ s₁ s₂ : EtaSlot c.1,
      FreeSemigroup.lift (v ∘ (etaEquiv c.1).symm) (etaWord c.1 s₁ s₂) = v s₁ * v s₂ :=
    fun s₁ s₂ ↦ by simp [etaWord]
  constructor
  · intro h
    refine ⟨fun s hs ↦ ?_, fun s₁ h₁ s₂ h₂ ↦ ?_, fun s₁ h₁ s₂ h₂ ↦ ?_,
      fun s₁ h₁ s₂ h₂ ↦ ?_, fun k i j ↦ ?_⟩
    · rw [← hvar s]
      refine h _ ?_
      simp only [etaRhsWords, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩)))
    · rw [← hword s₁ s₂]
      refine h _ ?_
      simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(s₁, s₂), ⟨h₁, h₂⟩, rfl⟩)))
    · rw [← hword s₁ s₂]
      refine h _ ?_
      simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(s₁, s₂), ⟨h₁, h₂⟩, rfl⟩))
    · rw [← hword s₁ s₂]
      refine h _ ?_
      simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inr ⟨(s₁, s₂), ⟨h₁, h₂⟩, rfl⟩)
    · rw [← hword (.unmA k i) (.unmB k j)]
      refine h _ ?_
      simp only [etaRhsWords, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨k, Finset.mem_univ _, (i, j), ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  · rintro ⟨hL, hLp, hB1, hB2, hU⟩ w hw
    simp only [etaRhsWords, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
    rcases hw with ((((⟨s, hs, rfl⟩ | ⟨⟨s₁, s₂⟩, ⟨h₁, h₂⟩, rfl⟩) |
      ⟨⟨s₁, s₂⟩, ⟨h₁, h₂⟩, rfl⟩) | ⟨⟨s₁, s₂⟩, ⟨h₁, h₂⟩, rfl⟩) | ⟨k, ⟨i, j⟩, _, rfl⟩)
    · rw [hvar]; exact hL s hs
    · rw [hword]; exact hLp s₁ h₁ s₂ h₂
    · rw [hword]; exact hB1 s₁ h₁ s₂ h₂
    · rw [hword]; exact hB2 s₁ h₁ s₂ h₂
    · rw [hword]; exact hU k i j

private def etaSlotMap {r₁ r₂ : EtaRaw} (hd : r₁.2.1 ≤ r₂.2.1)
    (emb : Fin r₁.2.2.length ↪o Fin r₂.2.2.length)
    (hemb : ∀ k : Fin r₁.2.2.length, r₁.2.2.get k ≤ r₂.2.2.get (emb k)) :
    EtaSlot r₁ → EtaSlot r₂
  | .mark1 => .mark1
  | .mark2 => .mark2
  | .lin i => .lin (Fin.castLE (hd 0) i)
  | .loop i => .loop (Fin.castLE (hd 1) i)
  | .bip1A i => .bip1A (Fin.castLE (hd 2) i)
  | .bip1B i => .bip1B (Fin.castLE (hd 3) i)
  | .bip2A i => .bip2A (Fin.castLE (hd 4) i)
  | .bip2B i => .bip2B (Fin.castLE (hd 5) i)
  | .unmA k i => .unmA (emb k) (Fin.castLE (hemb k).1 i)
  | .unmB k i => .unmB (emb k) (Fin.castLE (hemb k).2 i)

private lemma etaToEq_mono_of {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ eq ∈ w1RelAxioms, SatisfiesEquation T eq.2.1 eq.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2) :
    ∀ ⦃c₁ c₂ : EtaEnc⦄, etaRel c₁.1 c₂.1 →
      SatisfiesEquation T (etaToEq c₁).2.1 (etaToEq c₁).2.2 →
      SatisfiesEquation T (etaToEq c₂).2.1 (etaToEq c₂).2.2 := by
  intro c₁ c₂ ⟨hst, hd, hsub⟩ hsat
  obtain ⟨hcube_eq, _, _, _, _⟩ := eta_algebra hw1 heta
  obtain ⟨emb, hemb⟩ := Order.dominatedSubword_iff_exists_orderEmbedding.mp hsub
  let φ := etaSlotMap hd emb hemb
  let θ : Fin (Fintype.card (EtaSlot c₁.1)) → Fin (Fintype.card (EtaSlot c₂.1)) :=
    fun i ↦ etaEquiv c₂.1 (φ ((etaEquiv c₁.1).symm i))
  dsimp only [etaToEq] at hsat ⊢
  intro v
  have h1v := hsat (v ∘ θ)
  simp only [realize_addTerm] at h1v ⊢
  rw [← natLE_iff] at h1v ⊢
  have hle_lhs : (etaLhsTerm c₁.1).realize (v ∘ θ) = (etaLhsTerm c₂.1).realize v := by
    have hθ : ∀ s : EtaSlot c₁.1, v (θ (etaEquiv c₁.1 s)) = v (etaEquiv c₂.1 (φ s)) :=
      fun s ↦ by simp [θ]
    have hφ1 : φ .mark1 = .mark1 := rfl
    have hφ2 : φ .mark2 = .mark2 := rfl
    cases hk1 : c₁.1.1.kind <;> have hk2 : c₂.1.1.kind = c₁.1.1.kind := by rw [← hst, hk1]
    · simp only [etaLhsTerm, hk1, hk2, Term.realize_var, Function.comp_apply]
      rw [hθ .mark1, hφ1]
    · simp only [etaLhsTerm, hk1, hk2, realize_mulTerm, Term.realize_var, Function.comp_apply]
      rw [hθ .mark1, hφ1]
    · simp only [etaLhsTerm, hk1, hk2, realize_mulTerm, Term.realize_var, Function.comp_apply]
      rw [hθ .mark1, hθ .mark2, hφ1, hφ2]
    · simp only [etaLhsTerm, hk1, hk2, realize_powSuccTerm, Term.realize_var]
      exact hcube_eq _ _
  have hle_rhs : natLE ((etaRhsTerm c₁).realize (v ∘ θ)) ((etaRhsTerm c₂).realize v) := by
    let v₂ : EtaSlot c₂.1 → T := fun s ↦ v (etaEquiv c₂.1 s)
    have hcomp1 : v ∘ θ = (fun s ↦ v₂ (φ s)) ∘ (etaEquiv c₁.1).symm := by
      ext i; simp [θ, v₂]
    have hcomp2 : v = v₂ ∘ (etaEquiv c₂.1).symm := by
      ext i; simp [v₂]
    suffices hle_rhs' : natLE ((etaRhsTerm c₁).realize ((fun s ↦ v₂ (φ s)) ∘
        (etaEquiv c₁.1).symm)) ((etaRhsTerm c₂).realize (v₂ ∘ (etaEquiv c₂.1).symm)) by
      rwa [← hcomp1, ← hcomp2] at hle_rhs'
    rw [etaRhsTerm_realize]
    have hrefl := (etaRhsTerm_realize c₂ v₂).mp
      (natLE_refl ((etaRhsTerm c₂).realize (v₂ ∘ (etaEquiv c₂.1).symm)))
    refine ⟨fun s hs ↦ hrefl.1 (φ s) ?_, fun s₁ h₁ s₂ h₂ ↦ hrefl.2.1 (φ s₁) ?_ (φ s₂) ?_,
      fun s₁ h₁ s₂ h₂ ↦ hrefl.2.2.1 (φ s₁) ?_ (φ s₂) ?_,
      fun s₁ h₁ s₂ h₂ ↦ hrefl.2.2.2.1 (φ s₁) ?_ (φ s₂) ?_,
      fun k i j ↦ hrefl.2.2.2.2 (emb k) _ _⟩
    · simp only [etaLinSlots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        at hs ⊢
      rcases hs with (h1 | h2) | ⟨i, rfl⟩
      · split_ifs at h1 with hm1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
        exact Or.inl (Or.inl (by simp [φ, etaSlotMap, ← hst, hm1]))
      · split_ifs at h2 with hm2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
        exact Or.inl (Or.inr (by simp [φ, etaSlotMap, ← hst, hm2]))
      · exact Or.inr ⟨Fin.castLE (hd 0) i, rfl⟩
    · simp only [etaLoopSlots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        at h₁ ⊢
      rcases h₁ with (h1 | h2) | ⟨i, rfl⟩
      · split_ifs at h1 with hm1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
        exact Or.inl (Or.inl (by simp [φ, etaSlotMap, ← hst, hm1]))
      · split_ifs at h2 with hm2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
        exact Or.inl (Or.inr (by simp [φ, etaSlotMap, ← hst, hm2]))
      · exact Or.inr ⟨Fin.castLE (hd 1) i, rfl⟩
    · simp only [etaLoopSlots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        at h₂ ⊢
      rcases h₂ with (h1 | h2) | ⟨i, rfl⟩
      · split_ifs at h1 with hm1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
        exact Or.inl (Or.inl (by simp [φ, etaSlotMap, ← hst, hm1]))
      · split_ifs at h2 with hm2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
        exact Or.inl (Or.inr (by simp [φ, etaSlotMap, ← hst, hm2]))
      · exact Or.inr ⟨Fin.castLE (hd 1) i, rfl⟩
    · simp only [etaBip1ASlots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        at h₁ ⊢
      rcases h₁ with (h1 | h2) | ⟨i, rfl⟩
      · split_ifs at h1 with hm1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
        exact Or.inl (Or.inl (by simp [φ, etaSlotMap, ← hst, hm1]))
      · split_ifs at h2 with hm2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
        exact Or.inl (Or.inr (by simp [φ, etaSlotMap, ← hst, hm2]))
      · exact Or.inr ⟨Fin.castLE (hd 2) i, rfl⟩
    · simp only [etaBip1BSlots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        at h₂ ⊢
      rcases h₂ with h2 | ⟨i, rfl⟩
      · split_ifs at h2 with hm2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
        exact Or.inl (by simp [φ, etaSlotMap, ← hst, hm2])
      · exact Or.inr ⟨Fin.castLE (hd 3) i, rfl⟩
    · simp only [etaBip2ASlots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        at h₁ ⊢
      rcases h₁ with h2 | ⟨i, rfl⟩
      · split_ifs at h2 with hm2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
        exact Or.inl (by simp [φ, etaSlotMap, ← hst, hm2])
      · exact Or.inr ⟨Fin.castLE (hd 4) i, rfl⟩
    · simp only [etaBip2BSlots, Finset.mem_image, Finset.mem_univ, true_and] at h₂ ⊢
      rcases h₂ with ⟨i, rfl⟩
      exact ⟨Fin.castLE (hd 5) i, rfl⟩
  exact natLE_trans (hle_lhs ▸ h1v) hle_rhs

theorem etaToEq_mono : ∀ ⦃c₁ c₂ : EtaEnc⦄,
    etaRel c₁.1 c₂.1 →
    ∀ A : Bundled.{0} addIdempSemiring.Structure, A ∈ varietyW1With etaEq →
      SatisfiesEquation A (etaToEq c₁).2.1 (etaToEq c₁).2.2 →
      SatisfiesEquation A (etaToEq c₂).2.1 (etaToEq c₂).2.2 := by
  intro c₁ c₂ hrel A hA hsat
  obtain ⟨inst, hstr, hw1, heta⟩ := bundled_varietyW1With_laws A hA
  rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hsat ⊢
  exact @etaToEq_mono_of A inst hw1 heta c₁ c₂ hrel hsat

end EtaEncoding

end Papers.arxiv_2610_23478
