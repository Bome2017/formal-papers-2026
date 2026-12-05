module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10152.LockedSixCore

/-!
# The `12 * k ^ 2`-Vertex Planar Triangulation Family `(G_k)_{k ≥ 2}`

This module constructs the `12 * k ^ 2`-vertex planar inner-triangulation family
`lockedSixGraph k` (`k ≥ 2`) on top of `LockedSixCore` for Section 3 of `arXiv:2606.10152`:

* `prismEdges`, `prismTris`, `TubeVertex`, `tubePlacement`: `3`-fold symmetric capped tube
  sub-triangulation of depth `M ≥ 1` inside an arbitrary positively-oriented triangle.
* `LockedSixVertex k`, `card_lockedSixVertex`, `lockedSixPlacement k`, `lockedSixEdgeList k`,
  `lockedSixGraph k`: the `12 * k ^ 2`-vertex graph obtained by splicing the `15`-vertex core and
  three `(k ^ 2 - 2)`-deep capped tubes into `k ^ 2 - 2` outer concentric prism layers.
* `isPlanarDrawing_lockedSixGraph`, `faces_characterization_lockedSixGraph`: certified straight-line
  planar drawing and proof that every bounded face is an open Euclidean triangle bounded by a
  `3`-clique of `lockedSixGraph k`.
-/

public section

namespace Papers.arxiv_2606_10152

open Complex Function Set SimpleGraph
open scoped Papers.arxiv_2606_10152

/-! ### 1. Parametric Prism Chains and Capped Tubes -/

/-- Oriented edge list added by a single centroid-shrink prism step from `(a₀, a₁, a₂)` to
`(b₀, b₁, b₂)`. -/
def prismEdges {V : Type*} (a₀ a₁ a₂ b₀ b₁ b₂ : V) : List (V × V) :=
  [(a₀, b₂), (b₀, b₂), (b₁, b₂), (a₁, b₁), (a₂, b₁), (b₀, b₁), (a₀, b₀), (a₁, b₀), (a₂, b₂)]

/-- Positively-oriented triangle list replacing `(a₀, a₁, a₂)` in a prism step. -/
def prismTris {V : Type*} (a₀ a₁ a₂ b₀ b₁ b₂ : V) : List (V × V × V) :=
  [(b₀, b₁, b₂), (a₂, a₀, b₂), (a₀, b₀, b₂), (b₁, a₂, b₂), (a₁, a₂, b₁), (b₀, a₁, b₁),
    (a₀, a₁, b₀)]

/-- Vertices of a `3`-fold capped tube sub-triangulation of depth `M`. -/
inductive TubeVertex (M : ℕ) : Type
  | base (c : Fin 3)
  | ring (t : Fin M) (c : Fin 3)
  | ycap
  | rcap1
  | rcap2
  deriving DecidableEq

/-- Straight-line placement of `TubeVertex M` inside the triangle `(a₀, a₁, a₂)`. -/
noncomputable def tubePlacement (M : ℕ) (a₀ a₁ a₂ : ℂ) : TubeVertex M → ℂ
  | .base 0 => a₀
  | .base 1 => a₁
  | .base 2 => a₂
  | .ring t c =>
    let ctr := (1 / 3 : ℝ) • (a₀ + a₁ + a₂)
    let corner := match c with | 0 => a₀ | 1 => a₁ | 2 => a₂
    ctr + (((M : ℝ) - (t.1 : ℝ)) / ((M : ℝ) + 1)) • (corner - ctr)
  | .ycap => (1 / 3 : ℝ) • (a₀ + a₁ + a₂)
  | .rcap1 =>
    let ctr := (1 / 3 : ℝ) • (a₀ + a₁ + a₂)
    let p₀ := ctr + (1 / ((M : ℝ) + 1)) • (a₀ - ctr)
    let p₁ := ctr + (1 / ((M : ℝ) + 1)) • (a₁ - ctr)
    (1 / 3 : ℝ) • (p₀ + p₁ + ctr)
  | .rcap2 =>
    let ctr := (1 / 3 : ℝ) • (a₀ + a₁ + a₂)
    let p₀ := ctr + (1 / ((M : ℝ) + 1)) • (a₀ - ctr)
    let p₁ := ctr + (1 / ((M : ℝ) + 1)) • (a₁ - ctr)
    let rc1 := (1 / 3 : ℝ) • (p₀ + p₁ + ctr)
    (1 / 3 : ℝ) • (ctr + p₀ + rc1)

private def prismChainVerts {V : Type*} (f : ℕ → Fin 3 → V) : ℕ → List V
  | 0 => []
  | n + 1 => [f n 2, f n 1, f n 0] ++ prismChainVerts f n

private def prismChainEdges {V : Type*} (f : ℕ → Fin 3 → V) (b₀ b₁ b₂ : V) :
    ℕ → List (V × V)
  | 0 => []
  | 1 => prismEdges b₀ b₁ b₂ (f 0 0) (f 0 1) (f 0 2)
  | n + 2 =>
    prismEdges (f n 0) (f n 1) (f n 2) (f (n + 1) 0) (f (n + 1) 1) (f (n + 1) 2) ++
      prismChainEdges f b₀ b₁ b₂ (n + 1)

private def prismChainRestTris {V : Type*} (f : ℕ → Fin 3 → V) (b₀ b₁ b₂ : V) :
    ℕ → List (V × V × V)
  | 0 => []
  | 1 => (prismTris b₀ b₁ b₂ (f 0 0) (f 0 1) (f 0 2)).tail
  | n + 2 =>
    (prismTris (f n 0) (f n 1) (f n 2) (f (n + 1) 0) (f (n + 1) 1) (f (n + 1) 2)).tail ++
      prismChainRestTris f b₀ b₁ b₂ (n + 1)

private lemma mem_prismChainVerts {V : Type*} {f : ℕ → Fin 3 → V} :
    ∀ {m : ℕ} {v : V}, v ∈ prismChainVerts f m → ∃ t < m, ∃ c : Fin 3, v = f t c
  | 0, _, hv => by simp [prismChainVerts] at hv
  | m + 1, v, hv => by
    simp only [prismChainVerts, List.cons_append, List.nil_append, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv'
    · exact ⟨m, Nat.lt_succ_self m, 2, rfl⟩
    · exact ⟨m, Nat.lt_succ_self m, 1, rfl⟩
    · exact ⟨m, Nat.lt_succ_self m, 0, rfl⟩
    · obtain ⟨t, ht, c, rfl⟩ := mem_prismChainVerts hv'
      exact ⟨t, Nat.lt_succ_of_lt ht, c, rfl⟩

private lemma mem_prismChainVerts_of {V : Type*} (f : ℕ → Fin 3 → V) :
    ∀ {m t : ℕ}, t < m → ∀ c : Fin 3, f t c ∈ prismChainVerts f m
  | 0, _, ht, _ => (Nat.not_lt_zero _ ht).elim
  | m + 1, t, ht, c => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | htm
    · simp only [prismChainVerts, List.cons_append, List.nil_append, List.mem_cons]
      fin_cases c <;> simp
    · exact List.mem_append_right _ (mem_prismChainVerts_of f htm c)

private lemma validCellDecomp_prismChain {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {b₀ b₁ b₂ : V} {TL : List (V × V × V)}
    (h0 : ValidCellDecomp ν S VL EL ((b₀, b₁, b₂) :: TL))
    (f : ℕ → Fin 3 → V) (m : ℕ) (hm : 1 ≤ m) (α : ℕ → ℝ) (hα : ∀ n < m, 0 < α n ∧ α n < 1)
    (hf_notV : ∀ n < m, ∀ c : Fin 3, f n c ∉ VL)
    (hf_inj : ∀ n₁ < m, ∀ c₁, ∀ n₂ < m, ∀ c₂, f n₁ c₁ = f n₂ c₂ → n₁ = n₂ ∧ c₁ = c₂)
    (hf_step : ∀ n < m, ∀ c : Fin 3,
      let p : Fin 3 → V := fun j ↦ match n with
        | 0 => match j with | 0 => b₀ | 1 => b₁ | 2 => b₂
        | n' + 1 => f n' j
      ν (f n c) = (1 / 3 : ℝ) • (ν (p 0) + ν (p 1) + ν (p 2)) +
        α n • (ν (p c) - (1 / 3 : ℝ) • (ν (p 0) + ν (p 1) + ν (p 2)))) :
    ValidCellDecomp ν S (prismChainVerts f m ++ VL)
      (prismChainEdges f b₀ b₁ b₂ m ++ EL)
      ((f (m - 1) 0, f (m - 1) 1, f (m - 1) 2) :: (prismChainRestTris f b₀ b₁ b₂ m ++ TL)) := by
  suffices key : ∀ n, 1 ≤ n → n ≤ m →
      ValidCellDecomp ν S (prismChainVerts f n ++ VL)
        (prismChainEdges f b₀ b₁ b₂ n ++ EL)
        ((f (n - 1) 0, f (n - 1) 1, f (n - 1) 2) :: (prismChainRestTris f b₀ b₁ b₂ n ++ TL)) from
    key m hm le_rfl
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ hnm
    have hne : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → f n c₁ ≠ f n c₂ := fun c₁ c₂ hne heq ↦
      hne (hf_inj n hnm c₁ n hnm c₂ heq).2
    rcases n with _ | n'
    · obtain ⟨hα0, hα1⟩ := hα 0 hnm
      exact h0.doPrism (hf_notV 0 hnm 0) (hf_notV 0 hnm 1) (hf_notV 0 hnm 2)
        (hne 0 1 (by decide)) (hne 1 2 (by decide)) (hne 2 0 (by decide)) hα0 hα1
        (hf_step 0 hnm 0) (hf_step 0 hnm 1) (hf_step 0 hnm 2)
    · have hprev := ih (by omega) (by omega)
      have hn_lt : n' + 1 < m := hnm
      have hnot : ∀ c : Fin 3, f (n' + 1) c ∉ prismChainVerts f (n' + 1) ++ VL := by
        intro c hm'
        rcases List.mem_append.mp hm' with hm' | hm'
        · obtain ⟨t, ht, _, heq⟩ := mem_prismChainVerts hm'
          have := (hf_inj (n' + 1) hn_lt c t (by omega) _ heq).1; omega
        · exact hf_notV (n' + 1) hn_lt c hm'
      obtain ⟨hα0, hα1⟩ := hα (n' + 1) hn_lt
      have hd := hprev.doPrism (hnot 0) (hnot 1) (hnot 2)
        (hne 0 1 (by decide)) (hne 1 2 (by decide)) (hne 2 0 (by decide)) hα0 hα1
        (hf_step (n' + 1) hn_lt 0) (hf_step (n' + 1) hn_lt 1) (hf_step (n' + 1) hn_lt 2)
      simpa only [prismChainVerts, prismChainEdges, prismChainRestTris, prismEdges, prismTris,
        List.tail_cons, Nat.add_sub_cancel, List.cons_append, List.nil_append,
        List.append_assoc] using hd

private lemma tubePlacement_ring_step {M : ℕ} (a₀ a₁ a₂ : ℂ) {n : ℕ} (hn : n < M) (c : Fin 3) :
      let p : Fin 3 → TubeVertex M := fun j ↦ match n with
      | 0 => .base j
      | n' + 1 => .ring ⟨n', by omega⟩ j
    let α : ℝ := ((M : ℝ) - n) / ((M : ℝ) - n + 1)
    tubePlacement M a₀ a₁ a₂ (.ring ⟨n, hn⟩ c) =
      (1 / 3 : ℝ) • (tubePlacement M a₀ a₁ a₂ (p 0) +
        tubePlacement M a₀ a₁ a₂ (p 1) + tubePlacement M a₀ a₁ a₂ (p 2)) +
      α • (tubePlacement M a₀ a₁ a₂ (p c) -
        (1 / 3 : ℝ) • (tubePlacement M a₀ a₁ a₂ (p 0) +
          tubePlacement M a₀ a₁ a₂ (p 1) + tubePlacement M a₀ a₁ a₂ (p 2))) := by
  intro p α
  let ctr := (1 / 3 : ℝ) • (a₀ + a₁ + a₂)
  have hMsub : (n : ℝ) < (M : ℝ) := by exact_mod_cast hn
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  rcases n with _ | n'
  · have hctr0 : (1 / 3 : ℝ) • (tubePlacement M a₀ a₁ a₂ (p 0) +
        tubePlacement M a₀ a₁ a₂ (p 1) + tubePlacement M a₀ a₁ a₂ (p 2)) = ctr := rfl
    rw [hctr0]
    fin_cases c <;>
      { simp only [p, tubePlacement, Nat.cast_zero, sub_zero]
        have hcoef : ((M : ℝ) / ((M : ℝ) + 1)) = ((M : ℝ) - 0) / ((M : ℝ) - 0 + 1) := by ring
        change ctr + ((M : ℝ) / ((M : ℝ) + 1)) • (_ - ctr) = ctr + α • (_ - ctr)
        dsimp [α]; simp only [Nat.cast_zero, sub_zero] }
  · have hn' : n' < M := by omega
    have hctr1 : (1 / 3 : ℝ) • (tubePlacement M a₀ a₁ a₂ (p 0) +
        tubePlacement M a₀ a₁ a₂ (p 1) + tubePlacement M a₀ a₁ a₂ (p 2)) = ctr := by
      simp only [p, tubePlacement]; apply Complex.ext <;> simp [ctr] <;> ring
    rw [hctr1]
    have hsum_pos : (0 : ℝ) < (M : ℝ) - (n' : ℝ) := by
      have : (n' : ℝ) + 1 < (M : ℝ) := by exact_mod_cast hn
      linarith
    have hden_ne : (M : ℝ) - ((n' : ℝ) + 1) + 1 ≠ 0 := by linarith
    fin_cases c <;>
      { simp only [p, tubePlacement]
        rw [add_sub_cancel_left, smul_smul]
        congr 2
        dsimp [α]; push_cast; field_simp [hM1_ne, hsum_pos.ne', hden_ne]; ring }

private def tubeStep (M : ℕ) : ℕ → Fin 3 → TubeVertex M :=
  fun t c ↦ if ht : t < M then .ring ⟨t, ht⟩ c else .ycap

private def tubeIntVerts (M : ℕ) : List (TubeVertex M) :=
  [.rcap2, .rcap1, .ycap] ++ prismChainVerts (tubeStep M) M

private def tubeIntEdges (M : ℕ) : List (TubeVertex M × TubeVertex M) :=
  let r₀ : TubeVertex M := if h : 0 < M then .ring ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ 0 else .ycap
  let r₁ : TubeVertex M := if h : 0 < M then .ring ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ 1 else .ycap
  let r₂ : TubeVertex M := if h : 0 < M then .ring ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ 2 else .ycap
  [(TubeVertex.ycap, .rcap2), (r₀, .rcap2), (.rcap1, .rcap2),
   (r₀, .rcap1), (r₁, .rcap1), (.ycap, .rcap1),
   (r₀, .ycap), (r₁, .ycap), (r₂, .ycap)] ++
    prismChainEdges (tubeStep M) (.base 0) (.base 1) (.base 2) M

private def tubeTris (M : ℕ) : List (TubeVertex M × TubeVertex M × TubeVertex M) :=
  let r₀ : TubeVertex M := if h : 0 < M then .ring ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ 0 else .ycap
  let r₁ : TubeVertex M := if h : 0 < M then .ring ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ 1 else .ycap
  let r₂ : TubeVertex M := if h : 0 < M then .ring ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ 2 else .ycap
  [(.ycap, r₀, .rcap2), (r₀, .rcap1, .rcap2), (.rcap1, .ycap, .rcap2),
   (r₀, r₁, .rcap1), (r₁, .ycap, .rcap1), (r₁, r₂, .ycap), (r₂, r₀, .ycap)] ++
    prismChainRestTris (tubeStep M) (.base 0) (.base 1) (.base 2) M

private lemma mem_tubeIntVerts {M : ℕ} {w : TubeVertex M} (hw : w ∈ tubeIntVerts M) :
    w = .rcap2 ∨ w = .rcap1 ∨ w = .ycap ∨ ∃ t c, w = .ring t c := by
  simp only [tubeIntVerts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl) | hw'
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · obtain ⟨t, ht, c, rfl⟩ := mem_prismChainVerts hw'
    rw [tubeStep, dite_eq_left ht]
    exact .inr (.inr (.inr ⟨⟨t, ht⟩, c, rfl⟩))

private lemma validCellDecomp_tube {M : ℕ} (hM : 1 ≤ M) {a₀ a₁ a₂ : ℂ}
    (hori : 0 < triOrient a₀ a₁ a₂) :
    ValidCellDecomp (tubePlacement M a₀ a₁ a₂) (closedTriSet a₀ a₁ a₂)
      (tubeIntVerts M ++ [.base 0, .base 1, .base 2])
      (tubeIntEdges M ++ [(.base 0, .base 1), (.base 1, .base 2), (.base 2, .base 0)])
      (tubeTris M) := by
  have hlast : M - 1 < M := Nat.sub_lt hM zero_lt_one
  have h0 : ValidCellDecomp (tubePlacement M a₀ a₁ a₂) (closedTriSet a₀ a₁ a₂)
      [.base 0, .base 1, .base 2]
      [(.base 0, .base 1), (.base 1, .base 2), (.base 2, .base 0)]
      [(.base 0, .base 1, .base 2)] :=
    @ValidCellDecomp.initTri (TubeVertex M) (tubePlacement M a₀ a₁ a₂)
      (.base 0) (.base 1) (.base 2) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
      (by simpa [tubePlacement] using hori)
  have hchain := validCellDecomp_prismChain h0 (tubeStep M) M hM
    (fun n ↦ ((M : ℝ) - n) / ((M : ℝ) - n + 1))
    (fun n hn ↦ by
      have hn' : (n : ℝ) < (M : ℝ) := by exact_mod_cast hn
      exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩)
    (fun n hn c hm ↦ by
      simp only [tubeStep, dite_eq_left hn, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h)
    (fun n₁ h1 c₁ n₂ h2 c₂ heq ↦ by
      simp only [tubeStep, dite_eq_left h1, dite_eq_left h2] at heq
      injection heq with hfin hc; exact ⟨congrArg Fin.val hfin, hc⟩)
    (fun n hn c ↦ by
      rw [tubeStep, dite_eq_left hn]
      rcases n with _ | n'
      · fin_cases c <;> exact tubePlacement_ring_step a₀ a₁ a₂ hn _
      · have hn' : n' < M := by omega
        have hp : ∀ j : Fin 3, tubeStep M n' j = .ring ⟨n', hn'⟩ j := fun j ↦ dite_eq_left hn'
        simpa only [hp] using tubePlacement_ring_step a₀ a₁ a₂ hn c)
  have hf_last : ∀ c, tubeStep M (M - 1) c = .ring ⟨M - 1, hlast⟩ c := fun c ↦ dite_eq_left hlast
  simp only [hf_last] at hchain
  have hnot_ring : ∀ v : TubeVertex M, (∀ t c, v ≠ .ring t c) → (∀ c, v ≠ .base c) →
      v ∉ prismChainVerts (tubeStep M) M ++ [.base 0, .base 1, .base 2] := by
    intro v hnr hnb hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨t, ht, c, rfl⟩ := mem_prismChainVerts hm
      rw [tubeStep, dite_eq_left ht] at hnr
      exact hnr ⟨t, ht⟩ c rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> exact hnb _ rfl
  have hMsub : (((M - 1 : ℕ) : ℝ)) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
  have hy_pos : tubePlacement M a₀ a₁ a₂ .ycap = (1 / 3 : ℝ) •
      (tubePlacement M a₀ a₁ a₂ (.ring ⟨M - 1, hlast⟩ 0) +
       tubePlacement M a₀ a₁ a₂ (.ring ⟨M - 1, hlast⟩ 1) +
       tubePlacement M a₀ a₁ a₂ (.ring ⟨M - 1, hlast⟩ 2)) := by
    simp only [tubePlacement, hMsub]; apply Complex.ext <;> simp <;> ring
  have s1 := hchain.insertBary (hnot_ring _ (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)) hy_pos
  have hrc1_not : TubeVertex.rcap1 ∉
      TubeVertex.ycap :: (prismChainVerts (tubeStep M) M ++ [.base 0, .base 1, .base 2]) := by
    have hnr := hnot_ring .rcap1 (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
    simp only [List.mem_cons, not_or]
    exact ⟨(fun h ↦ by cases h), hnr⟩
  have hrc1_pos : tubePlacement M a₀ a₁ a₂ .rcap1 = (1 / 3 : ℝ) •
      (tubePlacement M a₀ a₁ a₂ (.ring ⟨M - 1, hlast⟩ 0) +
       tubePlacement M a₀ a₁ a₂ (.ring ⟨M - 1, hlast⟩ 1) +
       tubePlacement M a₀ a₁ a₂ .ycap) := by
    simp only [tubePlacement, hMsub, sub_sub_cancel]
  have s2 := s1.insertBary hrc1_not hrc1_pos
  have hp2 : ((.ring ⟨M - 1, hlast⟩ 0, .ring ⟨M - 1, hlast⟩ 1, TubeVertex.rcap1) ::
      (.ring ⟨M - 1, hlast⟩ 1, TubeVertex.ycap, TubeVertex.rcap1) ::
      (TubeVertex.ycap, .ring ⟨M - 1, hlast⟩ 0, TubeVertex.rcap1) ::
      (.ring ⟨M - 1, hlast⟩ 1, .ring ⟨M - 1, hlast⟩ 2, TubeVertex.ycap) ::
      (.ring ⟨M - 1, hlast⟩ 2, .ring ⟨M - 1, hlast⟩ 0, TubeVertex.ycap) ::
      (prismChainRestTris (tubeStep M) (.base 0) (.base 1) (.base 2) M ++ [])).Perm
      ((TubeVertex.ycap, .ring ⟨M - 1, hlast⟩ 0, TubeVertex.rcap1) ::
       (.ring ⟨M - 1, hlast⟩ 0, .ring ⟨M - 1, hlast⟩ 1, TubeVertex.rcap1) ::
       (.ring ⟨M - 1, hlast⟩ 1, TubeVertex.ycap, TubeVertex.rcap1) ::
       (.ring ⟨M - 1, hlast⟩ 1, .ring ⟨M - 1, hlast⟩ 2, TubeVertex.ycap) ::
       (.ring ⟨M - 1, hlast⟩ 2, .ring ⟨M - 1, hlast⟩ 0, TubeVertex.ycap) ::
       (prismChainRestTris (tubeStep M) (.base 0) (.base 1) (.base 2) M ++ [])) :=
    (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  have hrc2_not : TubeVertex.rcap2 ∉ TubeVertex.rcap1 ::
      TubeVertex.ycap :: (prismChainVerts (tubeStep M) M ++ [.base 0, .base 1, .base 2]) := by
    have hnr := hnot_ring .rcap2 (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
    simp only [List.mem_cons, not_or]
    exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), hnr⟩
  have hrc2_pos : tubePlacement M a₀ a₁ a₂ .rcap2 = (1 / 3 : ℝ) •
      (tubePlacement M a₀ a₁ a₂ .ycap +
       tubePlacement M a₀ a₁ a₂ (.ring ⟨M - 1, hlast⟩ 0) +
       tubePlacement M a₀ a₁ a₂ .rcap1) := by
    simp only [tubePlacement, hMsub, sub_sub_cancel]
  have s3 := (s2.permT hp2).insertBary hrc2_not hrc2_pos
  have hM0 : 0 < M := hM
  simpa only [tubeIntVerts, tubeIntEdges, tubeTris, dite_eq_left hM0,
    List.cons_append, List.nil_append, List.append_assoc, List.append_nil] using s3

/-! ### 2. The `12 * k ^ 2`-Vertex Graph Family `(lockedSixGraph k)_{k ≥ 2}` -/

/-- Vertices of the `12 * k ^ 2`-vertex planar inner-triangulation `lockedSixGraph k` (`k ≥ 2`). -/
inductive LockedSixVertex (k : ℕ) : Type
  | core (v : CoreVertex)
  | yout (s : Fin (k ^ 2 - 2)) (c : Fin 3)
  | gt (t : Fin (k ^ 2 - 2)) (c : Fin 3)
  | rt (t : Fin (k ^ 2 - 2)) (c : Fin 3)
  | yt (t : Fin (k ^ 2 - 2)) (c : Fin 3)
  | ycap (c : Fin 3)
  | rcap1 (c : Fin 3)
  | rcap2 (c : Fin 3)
  deriving DecidableEq

/-- Equivalence between `LockedSixVertex k` and `CoreVertex ⊕ (Fin 4 × Fin (k ^ 2 - 2) × Fin 3)
⊕ (Fin 3 × Fin 3)`. -/
def lockedSixEquiv (k : ℕ) :
    LockedSixVertex k ≃ CoreVertex ⊕ (Fin 4 × Fin (k ^ 2 - 2) × Fin 3) ⊕ (Fin 3 × Fin 3) where
  toFun
    | .core v => .inl v
    | .yout s c => .inr (.inl (0, s, c)) | .gt t c => .inr (.inl (1, t, c))
    | .rt t c => .inr (.inl (2, t, c)) | .yt t c => .inr (.inl (3, t, c))
    | .ycap c => .inr (.inr (0, c)) | .rcap1 c => .inr (.inr (1, c))
    | .rcap2 c => .inr (.inr (2, c))
  invFun
    | .inl v => .core v
    | .inr (.inl (0, s, c)) => .yout s c | .inr (.inl (1, t, c)) => .gt t c
    | .inr (.inl (2, t, c)) => .rt t c | .inr (.inl (3, t, c)) => .yt t c
    | .inr (.inr (0, c)) => .ycap c | .inr (.inr (1, c)) => .rcap1 c
    | .inr (.inr (2, c)) => .rcap2 c
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with v | ⟨i, t, c⟩ | ⟨i, c⟩
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

/-- Finite-type instance for `LockedSixVertex k`. -/
scoped instance instFintypeLockedSixVertex (k : ℕ) : Fintype (LockedSixVertex k) :=
  Fintype.ofEquiv _ (lockedSixEquiv k).symm

/-- Exact vertex count `12 * k ^ 2` for `k ≥ 2`. -/
theorem card_lockedSixVertex {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (LockedSixVertex k) = 12 * k ^ 2 := by
  rw [Fintype.card_congr (lockedSixEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_coreVertex]
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  omega

/-- Straight-line placement of `LockedSixVertex k` in `ℂ`. -/
noncomputable def lockedSixPlacement (k : ℕ) : LockedSixVertex k → ℂ
  | .core v => corePlacement v
  | .yout s c =>
    (((k ^ 2 - 2 : ℕ) : ℝ) + 1 - (s.1 : ℝ)) • corePlacement (.Y2 c)
  | .gt t c => tubePlacement (k ^ 2 - 2)
      (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c)) (corePlacement (.Y0 c)) (.ring t 0)
  | .rt t c => tubePlacement (k ^ 2 - 2)
      (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c)) (corePlacement (.Y0 c)) (.ring t 1)
  | .yt t c => tubePlacement (k ^ 2 - 2)
      (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c)) (corePlacement (.Y0 c)) (.ring t 2)
  | .ycap c => tubePlacement (k ^ 2 - 2)
      (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c)) (corePlacement (.Y0 c)) .ycap
  | .rcap1 c => tubePlacement (k ^ 2 - 2)
      (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c)) (corePlacement (.Y0 c)) .rcap1
  | .rcap2 c => tubePlacement (k ^ 2 - 2)
      (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c)) (corePlacement (.Y0 c)) .rcap2

private lemma two_le_sq {k : ℕ} (hk : 2 ≤ k) : 0 < k ^ 2 - 2 := by
  have : 4 ≤ k ^ 2 := by nlinarith
  omega

private def youtStep (k : ℕ) : ℕ → Fin 3 → LockedSixVertex k :=
  fun s c ↦ if hs : s + 1 < k ^ 2 - 2 then .yout ⟨s + 1, hs⟩ c else .core (.Y2 c)

private lemma validCellDecomp_outerY2 {k : ℕ} (hk : 2 ≤ k) :
    ValidCellDecomp (lockedSixPlacement k)
      (closedTriSet (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 0))
        (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 1))
        (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 2)))
      (prismChainVerts (youtStep k) (k ^ 2 - 2) ++
        [.yout ⟨0, two_le_sq hk⟩ 0, .yout ⟨0, two_le_sq hk⟩ 1, .yout ⟨0, two_le_sq hk⟩ 2])
      (prismChainEdges (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
        (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2) ++
        [(.yout ⟨0, two_le_sq hk⟩ 0, .yout ⟨0, two_le_sq hk⟩ 1),
         (.yout ⟨0, two_le_sq hk⟩ 1, .yout ⟨0, two_le_sq hk⟩ 2),
         (.yout ⟨0, two_le_sq hk⟩ 2, .yout ⟨0, two_le_sq hk⟩ 0)])
      ((.core (.Y2 0), .core (.Y2 1), .core (.Y2 2)) ::
        prismChainRestTris (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
          (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2)) := by
  have hM : 1 ≤ k ^ 2 - 2 := two_le_sq hk
  have h0_lt : 0 < k ^ 2 - 2 := hM
  have hsumY2 : corePlacement (.Y2 0) + corePlacement (.Y2 1) + corePlacement (.Y2 2) = 0 :=
    corePlacement_Y2_sum
  have hori0 : 0 < triOrient (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 0))
      (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 1))
      (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 2)) := by
    have hid : triOrient (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 0))
        (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 1))
        (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 2)) =
        (((k ^ 2 - 2 : ℕ) : ℝ) + 1) ^ 2 *
          triOrient (corePlacement (.Y2 0)) (corePlacement (.Y2 1)) (corePlacement (.Y2 2)) := by
      simp only [lockedSixPlacement, triOrient_apply, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Nat.cast_zero, sub_zero]; ring
    rw [hid]; exact mul_pos (sq_pos_of_pos (by positivity)) coreOrient_Y2
  have hinit : ValidCellDecomp (lockedSixPlacement k)
      (closedTriSet (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 0))
        (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 1))
        (lockedSixPlacement k (.yout ⟨0, h0_lt⟩ 2)))
      [.yout ⟨0, h0_lt⟩ 0, .yout ⟨0, h0_lt⟩ 1, .yout ⟨0, h0_lt⟩ 2]
      [(.yout ⟨0, h0_lt⟩ 0, .yout ⟨0, h0_lt⟩ 1), (.yout ⟨0, h0_lt⟩ 1, .yout ⟨0, h0_lt⟩ 2),
       (.yout ⟨0, h0_lt⟩ 2, .yout ⟨0, h0_lt⟩ 0)]
      [(.yout ⟨0, h0_lt⟩ 0, .yout ⟨0, h0_lt⟩ 1, .yout ⟨0, h0_lt⟩ 2)] :=
    @ValidCellDecomp.initTri (LockedSixVertex k) (lockedSixPlacement k)
      (.yout ⟨0, h0_lt⟩ 0) (.yout ⟨0, h0_lt⟩ 1) (.yout ⟨0, h0_lt⟩ 2)
      (fun h ↦ by injection h with _ hc; cases hc)
      (fun h ↦ by injection h with _ hc; cases hc)
      (fun h ↦ by injection h with _ hc; cases hc) hori0
  let pFun : ℕ → Fin 3 → LockedSixVertex k := fun n j ↦ match n with
    | 0 => .yout ⟨0, h0_lt⟩ j | n' + 1 => youtStep k n' j
  have hplace : ∀ n, n < k ^ 2 - 2 → ∀ c,
      lockedSixPlacement k (pFun n c) =
        (((k ^ 2 - 2 : ℕ) : ℝ) + 1 - (n : ℝ)) • corePlacement (.Y2 c) := by
    intro n hn c
    rcases n with _ | n'
    · fin_cases c <;> simp [pFun, lockedSixPlacement]
    · simp only [pFun, youtStep, dite_eq_left hn, lockedSixPlacement, Nat.cast_add, Nat.cast_one]
  have hchain := validCellDecomp_prismChain hinit (youtStep k) (k ^ 2 - 2) hM
    (fun n ↦ (((k ^ 2 - 2 : ℕ) : ℝ) - n) / (((k ^ 2 - 2 : ℕ) : ℝ) + 1 - n))
    (fun n hn ↦ by
      have hn' : (n : ℝ) < ((k ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast hn
      exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩)
    (fun n hn c hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      by_cases hs : n + 1 < k ^ 2 - 2
      · rw [youtStep, dite_eq_left hs] at hm
        rcases hm with h | h | h <;>
          { injection h with hfin _; exact absurd (congrArg Fin.val hfin) (by simp) }
      · rw [youtStep, dite_eq_right hs] at hm
        rcases hm with h | h | h <;> cases h)
    (fun n₁ h1 c₁ n₂ h2 c₂ heq ↦ by
      by_cases hs1 : n₁ + 1 < k ^ 2 - 2 <;> by_cases hs2 : n₂ + 1 < k ^ 2 - 2
      · rw [youtStep, dite_eq_left hs1, youtStep, dite_eq_left hs2] at heq
        injection heq with hfin hc
        have hval : n₁ + 1 = n₂ + 1 := congrArg Fin.val hfin
        exact ⟨by omega, hc⟩
      · rw [youtStep, dite_eq_left hs1, youtStep, dite_eq_right hs2] at heq
        cases heq
      · rw [youtStep, dite_eq_right hs1, youtStep, dite_eq_left hs2] at heq
        cases heq
      · rw [youtStep, dite_eq_right hs1, youtStep, dite_eq_right hs2] at heq
        injection heq with hcore; injection hcore with hc
        have hn1 : n₁ = k ^ 2 - 2 - 1 := by omega
        have hn2 : n₂ = k ^ 2 - 2 - 1 := by omega
        exact ⟨hn1.trans hn2.symm, hc⟩)
    (fun n hn c ↦ by
      have hp_prev : ∀ j, lockedSixPlacement k (pFun n j) =
          (((k ^ 2 - 2 : ℕ) : ℝ) + 1 - (n : ℝ)) • corePlacement (.Y2 j) :=
        fun j ↦ hplace n hn j
      have hctr : (1 / 3 : ℝ) •
          (lockedSixPlacement k (pFun n 0) + lockedSixPlacement k (pFun n 1) +
           lockedSixPlacement k (pFun n 2)) = 0 := by
        rw [hp_prev 0, hp_prev 1, hp_prev 2, ← smul_add, ← smul_add, hsumY2, smul_zero, smul_zero]
      have hgoal : lockedSixPlacement k (youtStep k n c) =
          (1 / 3 : ℝ) • (lockedSixPlacement k (pFun n 0) + lockedSixPlacement k (pFun n 1) +
            lockedSixPlacement k (pFun n 2)) +
          ((((k ^ 2 - 2 : ℕ) : ℝ) - n) / (((k ^ 2 - 2 : ℕ) : ℝ) + 1 - n)) •
            (lockedSixPlacement k (pFun n c) - (1 / 3 : ℝ) •
              (lockedSixPlacement k (pFun n 0) + lockedSixPlacement k (pFun n 1) +
                lockedSixPlacement k (pFun n 2))) := by
        rw [hctr, zero_add, sub_zero, hp_prev c, smul_smul]
        have hcur : lockedSixPlacement k (youtStep k n c) =
            (((k ^ 2 - 2 : ℕ) : ℝ) - n) • corePlacement (.Y2 c) := by
          by_cases hs : n + 1 < k ^ 2 - 2
          · simp only [youtStep, dite_eq_left hs, lockedSixPlacement, Nat.cast_add, Nat.cast_one]
            congr 1; ring
          · have hn_eq : n = k ^ 2 - 2 - 1 := by omega
            rw [youtStep, dite_eq_right hs]
            simp only [lockedSixPlacement, hn_eq, Nat.cast_sub hM, Nat.cast_one]
            norm_num
        rw [hcur]; congr 1
        have hne0 : (((k ^ 2 - 2 : ℕ) : ℝ) + 1 - n) ≠ 0 := by
          have : (n : ℝ) < ((k ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast hn
          linarith
        field_simp
      rcases n with _ | n'
      · fin_cases c <;> exact hgoal
      · exact hgoal)
  have hlast_y2 : ∀ c, youtStep k (k ^ 2 - 2 - 1) c = .core (.Y2 c) := fun c ↦
    dite_eq_right (fun h ↦ by omega)
  simpa only [hlast_y2, List.append_nil] using hchain

private def tubeMap (k : ℕ) (c : Fin 3) : TubeVertex (k ^ 2 - 2) → LockedSixVertex k
  | .base 0 => .core (.R1 (c + 1))
  | .base 1 => .core (.R0 c)
  | .base 2 => .core (.Y0 c)
  | .ring t 0 => .gt t c
  | .ring t 1 => .rt t c
  | .ring t 2 => .yt t c
  | .ycap => .ycap c
  | .rcap1 => .rcap1 c
  | .rcap2 => .rcap2 c

private lemma injective_tubeMap (k : ℕ) (c : Fin 3) : Injective (tubeMap k c) := by
  intro a b hab
  cases a with
  | base i =>
    cases b with
    | base j =>
      fin_cases i <;> fin_cases j <;> simp only [tubeMap] at hab <;> dsimp only at * <;>
        cases hab
    | ring t' j => fin_cases i <;> fin_cases j <;> simp [tubeMap] at hab
    | ycap | rcap1 | rcap2 => fin_cases i <;> simp [tubeMap] at hab
  | ring t i =>
    cases b with
    | base j => fin_cases i <;> fin_cases j <;> simp [tubeMap] at hab
    | ring t' j =>
      fin_cases i <;> fin_cases j <;> simp only [tubeMap] at hab <;> dsimp only at * <;>
        cases hab <;> rfl
    | ycap | rcap1 | rcap2 => fin_cases i <;> simp [tubeMap] at hab
  | ycap =>
    cases b with
    | base j => fin_cases j <;> simp [tubeMap] at hab
    | ring _ j => fin_cases j <;> simp [tubeMap] at hab
    | ycap => rfl
    | rcap1 | rcap2 => simp [tubeMap] at hab
  | rcap1 =>
    cases b with
    | base j => fin_cases j <;> simp [tubeMap] at hab
    | ring _ j => fin_cases j <;> simp [tubeMap] at hab
    | rcap1 => rfl
    | ycap | rcap2 => simp [tubeMap] at hab
  | rcap2 =>
    cases b with
    | base j => fin_cases j <;> simp [tubeMap] at hab
    | ring _ j => fin_cases j <;> simp [tubeMap] at hab
    | rcap2 => rfl
    | ycap | rcap1 => simp [tubeMap] at hab

private lemma tubeMap_ne_core_yout {k : ℕ} {c : Fin 3} {w : TubeVertex (k ^ 2 - 2)}
    (hw : w ∈ tubeIntVerts (k ^ 2 - 2)) :
    (∀ v, tubeMap k c w ≠ .core v) ∧ (∀ s d, tubeMap k c w ≠ .yout s d) ∧
      ∀ {c' : Fin 3} {w' : TubeVertex (k ^ 2 - 2)}, w' ∈ tubeIntVerts (k ^ 2 - 2) →
        c ≠ c' → tubeMap k c w ≠ tubeMap k c' w' := by
  have hcases := mem_tubeIntVerts hw
  have hnot_core : ∀ v, tubeMap k c w ≠ .core v := fun v h ↦ by
    rcases hcases with rfl | rfl | rfl | ⟨t, j, rfl⟩
    · cases h
    · cases h
    · cases h
    · fin_cases j <;> cases h
  have hnot_yout : ∀ s d, tubeMap k c w ≠ .yout s d := fun s d h ↦ by
    rcases hcases with rfl | rfl | rfl | ⟨t, j, rfl⟩
    · cases h
    · cases h
    · cases h
    · fin_cases j <;> cases h
  refine ⟨hnot_core, hnot_yout, fun {c' w'} hw' hcc' h ↦ ?_⟩
  have hc' := mem_tubeIntVerts hw'
  rcases hcases with rfl | rfl | rfl | ⟨t, j, rfl⟩ <;>
    rcases hc' with rfl | rfl | rfl | ⟨t', j', rfl⟩
  · injection h with heq; exact hcc' heq
  · cases h
  · cases h
  · fin_cases j' <;> cases h
  · cases h
  · injection h with heq; exact hcc' heq
  · cases h
  · fin_cases j' <;> cases h
  · cases h
  · cases h
  · injection h with heq; exact hcc' heq
  · fin_cases j' <;> cases h
  · fin_cases j <;> cases h
  · fin_cases j <;> cases h
  · fin_cases j <;> cases h
  · fin_cases j <;> fin_cases j' <;> simp only [tubeMap] at h <;> dsimp only at * <;>
      cases h <;> exact hcc' rfl

private def lockedSixVertsOfK (k : ℕ) (hk : 2 ≤ k) : List (LockedSixVertex k) :=
  let h0 := two_le_sq hk
  (tubeIntVerts (k ^ 2 - 2)).map (tubeMap k 2) ++
    (tubeIntVerts (k ^ 2 - 2)).map (tubeMap k 1) ++
    (tubeIntVerts (k ^ 2 - 2)).map (tubeMap k 0) ++
    coreIntVerts.map .core ++
    (prismChainVerts (youtStep k) (k ^ 2 - 2) ++
      [.yout ⟨0, h0⟩ 0, .yout ⟨0, h0⟩ 1, .yout ⟨0, h0⟩ 2])

private def lockedSixEdgesOf (k : ℕ) (hk : 2 ≤ k) :
    List (LockedSixVertex k × LockedSixVertex k) :=
  let h0 := two_le_sq hk
  let mapE := fun (c : Fin 3) (p : TubeVertex (k ^ 2 - 2) × TubeVertex (k ^ 2 - 2)) ↦
    (tubeMap k c p.1, tubeMap k c p.2)
  (tubeIntEdges (k ^ 2 - 2)).map (mapE 2) ++
    (tubeIntEdges (k ^ 2 - 2)).map (mapE 1) ++
    (tubeIntEdges (k ^ 2 - 2)).map (mapE 0) ++
    coreIntEdges.map (fun p ↦ (.core p.1, .core p.2)) ++
    (prismChainEdges (youtStep k) (.yout ⟨0, h0⟩ 0) (.yout ⟨0, h0⟩ 1)
        (.yout ⟨0, h0⟩ 2) (k ^ 2 - 2) ++
      [(.yout ⟨0, h0⟩ 0, .yout ⟨0, h0⟩ 1), (.yout ⟨0, h0⟩ 1, .yout ⟨0, h0⟩ 2),
       (.yout ⟨0, h0⟩ 2, .yout ⟨0, h0⟩ 0)])

private def lockedSixTrisOf (k : ℕ) (hk : 2 ≤ k) :
    List (LockedSixVertex k × LockedSixVertex k × LockedSixVertex k) :=
  let h0 := two_le_sq hk
  let mapT := fun (c : Fin 3)
      (t : TubeVertex (k ^ 2 - 2) × TubeVertex (k ^ 2 - 2) × TubeVertex (k ^ 2 - 2)) ↦
    (tubeMap k c t.1, tubeMap k c t.2.1, tubeMap k c t.2.2)
  (tubeTris (k ^ 2 - 2)).map (mapT 2) ++
    (tubeTris (k ^ 2 - 2)).map (mapT 1) ++
    (tubeTris (k ^ 2 - 2)).map (mapT 0) ++
    (coreTris.drop 3).map (fun t ↦ (.core t.1, .core t.2.1, .core t.2.2)) ++
    prismChainRestTris (youtStep k) (.yout ⟨0, h0⟩ 0) (.yout ⟨0, h0⟩ 1)
      (.yout ⟨0, h0⟩ 2) (k ^ 2 - 2)

/-- Oriented edge list of `lockedSixGraph k`. -/
def lockedSixEdgeList (k : ℕ) : List (LockedSixVertex k × LockedSixVertex k) :=
  if hk : 2 ≤ k then lockedSixEdgesOf k hk else []

/-- The `12 * k ^ 2`-vertex planar inner-triangulation `G_k` for `\label{thm:locked-6}`. -/
def lockedSixGraph (k : ℕ) : SimpleGraph (LockedSixVertex k) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ lockedSixEdgeList k ∨ (v, u) ∈ lockedSixEdgeList k)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `lockedSixGraph k`. -/
scoped instance instDecidableRelLockedSixGraphAdj (k : ℕ) : DecidableRel (lockedSixGraph k).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u, v) ∈ lockedSixEdgeList k ∨ (v, u) ∈ lockedSixEdgeList k)))

private lemma validCellDecomp_lockedSix {k : ℕ} (hk : 2 ≤ k) :
    ValidCellDecomp (lockedSixPlacement k)
      (closedTriSet (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 0))
        (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 1))
        (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 2)))
      (lockedSixVertsOfK k hk) (lockedSixEdgesOf k hk) (lockedSixTrisOf k hk) := by
  have hM : 1 ≤ k ^ 2 - 2 := two_le_sq hk
  have houter := validCellDecomp_outerY2 hk
  have hnot_outer : ∀ (w : CoreVertex), w ∈ coreIntVerts →
      LockedSixVertex.core w ∉
        prismChainVerts (youtStep k) (k ^ 2 - 2) ++
          [.yout ⟨0, two_le_sq hk⟩ 0, .yout ⟨0, two_le_sq hk⟩ 1, .yout ⟨0, two_le_sq hk⟩ 2] := by
    intro w hw hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨t, ht, c, heq⟩ := mem_prismChainVerts hm
      by_cases hs : t + 1 < k ^ 2 - 2
      · rw [youtStep, dite_eq_left hs] at heq; cases heq
      · rw [youtStep, dite_eq_right hs] at heq
        injection heq with hw_eq; subst hw_eq
        exact not_mem_coreIntVerts_Y2 c hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h
  have s_core := ValidCellDecomp.spliceSub LockedSixVertex.core houter
    (fun _ _ h ↦ by injection h) validCellDecomp_core hnot_outer (fun _ ↦ rfl)
  rw [coreTris_eq_cons3, List.map_cons, List.map_cons, List.map_cons,
    List.cons_append, List.cons_append, List.cons_append] at s_core
  change ValidCellDecomp (lockedSixPlacement k) _ _ _
    ((tubeMap k 0 (.base 0), tubeMap k 0 (.base 1), tubeMap k 0 (.base 2)) ::
     (tubeMap k 1 (.base 0), tubeMap k 1 (.base 1), tubeMap k 1 (.base 2)) ::
     (tubeMap k 2 (.base 0), tubeMap k 2 (.base 1), tubeMap k 2 (.base 2)) ::
     ((coreTris.drop 3).map (fun t ↦ (LockedSixVertex.core t.1, .core t.2.1, .core t.2.2)) ++
      prismChainRestTris (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
        (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2))) at s_core
  have hmap_tube : ∀ (c : Fin 3) (w : TubeVertex (k ^ 2 - 2)),
      lockedSixPlacement k (tubeMap k c w) =
        tubePlacement (k ^ 2 - 2) (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c))
          (corePlacement (.Y0 c)) w := fun c w ↦ by
    cases w with
    | base j => fin_cases j <;> rfl
    | ring t j => fin_cases j <;> rfl
    | ycap | rcap1 | rcap2 => rfl
  have hori_tube : ∀ c : Fin 3, 0 < triOrient (corePlacement (.R1 (c + 1)))
      (corePlacement (.R0 c)) (corePlacement (.Y0 c)) := coreOrient_tubeBase
  have hnot_c_base : ∀ (c : Fin 3) {w : TubeVertex (k ^ 2 - 2)}, w ∈ tubeIntVerts (k ^ 2 - 2) →
      tubeMap k c w ∉ (coreIntVerts.map LockedSixVertex.core ++
        (prismChainVerts (youtStep k) (k ^ 2 - 2) ++
          [.yout ⟨0, two_le_sq hk⟩ 0, .yout ⟨0, two_le_sq hk⟩ 1,
           .yout ⟨0, two_le_sq hk⟩ 2])) := by
    intro c w hw hm
    obtain ⟨hnc, hny, _⟩ := tubeMap_ne_core_yout hw
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp hm; exact hnc v hv.symm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨t, ht, d, hd⟩ := mem_prismChainVerts hm
        by_cases hs : t + 1 < k ^ 2 - 2
        · rw [youtStep, dite_eq_left hs] at hd; exact hny _ _ hd
        · rw [youtStep, dite_eq_right hs] at hd; exact hnc _ hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> exact hny _ _ h
  have s_0 := ValidCellDecomp.spliceSub (tubeMap k 0) s_core (injective_tubeMap k 0)
    (validCellDecomp_tube hM (hori_tube 0)) (fun w hw ↦ hnot_c_base 0 hw) (hmap_tube 0)
  have hp_1 : ((tubeTris (k ^ 2 - 2)).map
      (fun t ↦ (tubeMap k 0 t.1, tubeMap k 0 t.2.1, tubeMap k 0 t.2.2)) ++
      (tubeMap k 1 (.base 0), tubeMap k 1 (.base 1), tubeMap k 1 (.base 2)) ::
      (tubeMap k 2 (.base 0), tubeMap k 2 (.base 1), tubeMap k 2 (.base 2)) ::
      ((coreTris.drop 3).map (fun t ↦ (LockedSixVertex.core t.1, .core t.2.1, .core t.2.2)) ++
       prismChainRestTris (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
         (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2))).Perm
      ((tubeMap k 1 (.base 0), tubeMap k 1 (.base 1), tubeMap k 1 (.base 2)) ::
       ((tubeTris (k ^ 2 - 2)).map
         (fun t ↦ (tubeMap k 0 t.1, tubeMap k 0 t.2.1, tubeMap k 0 t.2.2)) ++
        (tubeMap k 2 (.base 0), tubeMap k 2 (.base 1), tubeMap k 2 (.base 2)) ::
        ((coreTris.drop 3).map (fun t ↦ (LockedSixVertex.core t.1, .core t.2.1, .core t.2.2)) ++
         prismChainRestTris (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
           (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2)))) := List.perm_middle
  have s_1 := ValidCellDecomp.spliceSub (tubeMap k 1) (s_0.permT hp_1) (injective_tubeMap k 1)
    (validCellDecomp_tube hM (hori_tube 1)) (fun w hw hm ↦ by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨w', hw', heq⟩ := List.mem_map.mp hm
        exact (tubeMap_ne_core_yout hw).2.2 hw' (by decide) heq.symm
      · exact hnot_c_base 1 hw hm) (hmap_tube 1)
  have hp_2 : ((tubeTris (k ^ 2 - 2)).map
      (fun t ↦ (tubeMap k 1 t.1, tubeMap k 1 t.2.1, tubeMap k 1 t.2.2)) ++
      ((tubeTris (k ^ 2 - 2)).map
        (fun t ↦ (tubeMap k 0 t.1, tubeMap k 0 t.2.1, tubeMap k 0 t.2.2)) ++
       (tubeMap k 2 (.base 0), tubeMap k 2 (.base 1), tubeMap k 2 (.base 2)) ::
       ((coreTris.drop 3).map (fun t ↦ (LockedSixVertex.core t.1, .core t.2.1, .core t.2.2)) ++
        prismChainRestTris (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
          (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2)))).Perm
      ((tubeMap k 2 (.base 0), tubeMap k 2 (.base 1), tubeMap k 2 (.base 2)) ::
       ((tubeTris (k ^ 2 - 2)).map
         (fun t ↦ (tubeMap k 1 t.1, tubeMap k 1 t.2.1, tubeMap k 1 t.2.2)) ++
        (tubeTris (k ^ 2 - 2)).map
         (fun t ↦ (tubeMap k 0 t.1, tubeMap k 0 t.2.1, tubeMap k 0 t.2.2)) ++
        ((coreTris.drop 3).map (fun t ↦ (LockedSixVertex.core t.1, .core t.2.1, .core t.2.2)) ++
         prismChainRestTris (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0) (.yout ⟨0, two_le_sq hk⟩ 1)
           (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2)))) := by
    rw [← List.append_assoc]; exact List.perm_middle
  have s_2 := ValidCellDecomp.spliceSub (tubeMap k 2) (s_1.permT hp_2) (injective_tubeMap k 2)
    (validCellDecomp_tube hM (hori_tube 2)) (fun w hw hm ↦ by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨w', hw', heq⟩ := List.mem_map.mp hm
        exact (tubeMap_ne_core_yout hw).2.2 hw' (by decide) heq.symm
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨w', hw', heq⟩ := List.mem_map.mp hm
          exact (tubeMap_ne_core_yout hw).2.2 hw' (by decide) heq.symm
        · exact hnot_c_base 2 hw hm) (hmap_tube 2)
  simpa only [lockedSixVertsOfK, lockedSixEdgesOf, lockedSixTrisOf, List.append_assoc] using s_2

private lemma mem_lockedSixVertsOfK {k : ℕ} (hk : 2 ≤ k) (v : LockedSixVertex k) :
    v ∈ lockedSixVertsOfK k hk := by
  have hM : 1 ≤ k ^ 2 - 2 := two_le_sq hk
  have hm_tube : ∀ (c : Fin 3) (w : TubeVertex (k ^ 2 - 2)), w ∈ tubeIntVerts (k ^ 2 - 2) →
      tubeMap k c w ∈ lockedSixVertsOfK k hk := fun c w hw ↦ by
    fin_cases c <;> simp only [lockedSixVertsOfK, List.mem_append, List.mem_map]
    · exact .inl (.inl (.inr ⟨w, hw, rfl⟩))
    · exact .inl (.inl (.inl (.inr ⟨w, hw, rfl⟩)))
    · exact .inl (.inl (.inl (.inl ⟨w, hw, rfl⟩)))
  have hm_chain : ∀ t < k ^ 2 - 2, ∀ c : Fin 3, youtStep k t c ∈ lockedSixVertsOfK k hk :=
    fun t ht c ↦ by
      simp only [lockedSixVertsOfK, List.mem_append]
      exact .inr (.inl (mem_prismChainVerts_of (youtStep k) ht c))
  have hm_ring : ∀ (c : Fin 3) (t : Fin (k ^ 2 - 2)) (j : Fin 3),
      TubeVertex.ring t j ∈ tubeIntVerts (k ^ 2 - 2) := fun c t j ↦ by
    simp only [tubeIntVerts, List.mem_append]; right
    have heq : tubeStep (k ^ 2 - 2) t.1 j = .ring t j := by
      rw [tubeStep, dite_eq_left t.2]
    exact heq ▸ mem_prismChainVerts_of (tubeStep (k ^ 2 - 2)) t.2 j
  cases v with
  | core u =>
    cases u with
    | R0 c =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (mem_coreIntVerts_of_ne_Y2 (v := .R0 c) (fun _ h ↦ by cases h))))
    | R1 c =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (mem_coreIntVerts_of_ne_Y2 (v := .R1 c) (fun _ h ↦ by cases h))))
    | Y0 c =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (mem_coreIntVerts_of_ne_Y2 (v := .Y0 c) (fun _ h ↦ by cases h))))
    | Y1 c =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (mem_coreIntVerts_of_ne_Y2 (v := .Y1 c) (fun _ h ↦ by cases h))))
    | Y2 c =>
      have hlast := hm_chain (k ^ 2 - 2 - 1) (Nat.sub_lt hM zero_lt_one) c
      rwa [youtStep, dite_eq_right (by omega)] at hlast
  | yout s c =>
    rcases Nat.eq_zero_or_pos s.1 with hs0 | hspos
    · have hs' : s = ⟨0, two_le_sq hk⟩ := Fin.ext hs0
      subst hs'; simp only [lockedSixVertsOfK, List.mem_append, List.mem_cons]
      fin_cases c <;> simp
    · have hs_step := hm_chain (s.1 - 1) (by omega) c
      have hlt : (s.1 - 1) + 1 < k ^ 2 - 2 := by omega
      rw [youtStep, dite_eq_left hlt] at hs_step
      rwa [show (⟨s.1 - 1 + 1, hlt⟩ : Fin (k ^ 2 - 2)) = s from
        Fin.ext (by dsimp; omega)] at hs_step
  | gt t c => exact hm_tube c (.ring t 0) (hm_ring c t 0)
  | rt t c => exact hm_tube c (.ring t 1) (hm_ring c t 1)
  | yt t c => exact hm_tube c (.ring t 2) (hm_ring c t 2)
  | ycap c => exact hm_tube c .ycap (by simp [tubeIntVerts])
  | rcap1 c => exact hm_tube c .rcap1 (by simp [tubeIntVerts])
  | rcap2 c => exact hm_tube c .rcap2 (by simp [tubeIntVerts])

private lemma lockedSixGraph_adj_iff_edges {k : ℕ} (hk : 2 ≤ k) (u v : LockedSixVertex k) :
    (lockedSixGraph k).Adj u v ↔
      (u, v) ∈ lockedSixEdgesOf k hk ∨ (v, u) ∈ lockedSixEdgesOf k hk := by
  have hdec := validCellDecomp_lockedSix hk
  have hEL : lockedSixEdgeList k = lockedSixEdgesOf k hk := dite_eq_left hk
  simp only [lockedSixGraph, hEL]
  constructor
  · exact fun h ↦ h.2
  · refine fun h ↦ ⟨?_, h⟩
    rcases h with h | h
    · exact (hdec.edges_valid _ h).2.2
    · exact (hdec.edges_valid _ h).2.2.symm

/-- Straight-line planar drawing certificate for `lockedSixGraph k` (`k ≥ 2`). -/
theorem isPlanarDrawing_lockedSixGraph {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixGraph k).IsPlanarDrawing (lockedSixPlacement k)
      (fun u v _ ↦ _root_.Path.segment (lockedSixPlacement k u) (lockedSixPlacement k v)) :=
  (validCellDecomp_lockedSix hk).isPlanarDrawing (mem_lockedSixVertsOfK hk)
    (lockedSixGraph_adj_iff_edges hk)

/-- Every bounded face of the straight-line drawing of `lockedSixGraph k` (`k ≥ 2`) is an open
Euclidean triangle bounded by a `3`-clique of `lockedSixGraph k`, and the exterior is unbounded. -/
theorem faces_characterization_lockedSixGraph {k : ℕ} (hk : 2 ≤ k) :
    let D := planarDrawingSet (lockedSixGraph k) (lockedSixPlacement k)
      (fun u v _ ↦ _root_.Path.segment (lockedSixPlacement k u) (lockedSixPlacement k v))
    (∀ f : ConnectedComponents ↥Dᶜ, Bornology.IsBounded (faceSet D f) →
      ∃ a b d : LockedSixVertex k, (lockedSixGraph k).IsClique {a, b, d} ∧
        0 < triOrient (lockedSixPlacement k a) (lockedSixPlacement k b)
          (lockedSixPlacement k d) ∧
        faceSet D f = openTriSet (lockedSixPlacement k a) (lockedSixPlacement k b)
          (lockedSixPlacement k d) ∧
        frontier (faceSet D f) =
          closedSegSet (lockedSixPlacement k a) (lockedSixPlacement k b) ∪
          closedSegSet (lockedSixPlacement k b) (lockedSixPlacement k d) ∪
          closedSegSet (lockedSixPlacement k d) (lockedSixPlacement k a)) ∧
    (∃ f_ext : ConnectedComponents ↥Dᶜ, ¬ Bornology.IsBounded (faceSet D f_ext)) := by
  have hori0 : 0 < triOrient (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 0))
      (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 1))
      (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 2)) := by
    have hid : triOrient (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 0))
        (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 1))
        (lockedSixPlacement k (.yout ⟨0, two_le_sq hk⟩ 2)) =
        (((k ^ 2 - 2 : ℕ) : ℝ) + 1) ^ 2 *
          triOrient (corePlacement (.Y2 0)) (corePlacement (.Y2 1)) (corePlacement (.Y2 2)) := by
      simp only [lockedSixPlacement, triOrient_apply, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Nat.cast_zero, sub_zero]; ring
    rw [hid]; exact mul_pos (sq_pos_of_pos (by positivity)) coreOrient_Y2
  exact (validCellDecomp_lockedSix hk).faces_characterization hori0
    (mem_lockedSixVertsOfK hk) (lockedSixGraph_adj_iff_edges hk)

end Papers.arxiv_2606_10152
