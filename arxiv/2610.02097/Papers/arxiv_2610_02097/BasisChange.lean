module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02097.ToricCode

import Mathlib.Tactic.Ring

/-!
# Local Stabilizer Basis Change and General-to-Diagonal Reduction

Constructive plaquette path lifting (`L = H * G2`), local stabilizer basis change over
`\mathbb{Z}_N` and `\mathbb{Z}_2` (Lemmas 3 and 2 of arXiv:2610.02097v2), and reduction of general
local $e$-$m$ exchanging symmetries to diagonal exchanges.
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

/-! ## 1. Plaquette path lifting (`L = H * G2`) -/

section PlaquettePathLifting

/-- Elementary horizontal plaquette transition vector from `r` to `(r.1 + 1, r.2)`. -/
def horizStep (Lx Ly N : ℕ) (r : Coord Lx Ly) : Edge Lx Ly → ZMod N :=
  -Pi.single (vEdge (r.1 + 1, r.2)) 1

/-- Definitional expansion of `horizStep`. -/
theorem horizStep_def (Lx Ly N : ℕ) (r : Coord Lx Ly) :
    horizStep Lx Ly N r = -Pi.single (vEdge (r.1 + 1, r.2)) 1 := by rfl

/-- Entrywise evaluation of `horizStep`. -/
@[simp] theorem horizStep_apply (Lx Ly N : ℕ) (r : Coord Lx Ly) (e : Edge Lx Ly) :
    horizStep Lx Ly N r e = if e = vEdge (r.1 + 1, r.2) then -1 else 0 := by
  rw [horizStep_def, Pi.neg_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Elementary vertical plaquette transition vector from `r` to `(r.1, r.2 + 1)`. -/
def vertStep (Lx Ly N : ℕ) (r : Coord Lx Ly) : Edge Lx Ly → ZMod N :=
  Pi.single (hEdge (r.1, r.2 + 1)) 1

/-- Definitional expansion of `vertStep`. -/
theorem vertStep_def (Lx Ly N : ℕ) (r : Coord Lx Ly) :
    vertStep Lx Ly N r = Pi.single (hEdge (r.1, r.2 + 1)) 1 := by rfl

/-- Entrywise evaluation of `vertStep`. -/
@[simp] theorem vertStep_apply (Lx Ly N : ℕ) (r : Coord Lx Ly) (e : Edge Lx Ly) :
    vertStep Lx Ly N r e = if e = hEdge (r.1, r.2 + 1) then 1 else 0 := by
  rw [vertStep_def, Pi.single_apply]

/-- Action of `G2ᵀ` on `horizStep r` equals `e_{(r.1 + 1, r.2)} - e_r`. -/
theorem G2_transpose_mulVec_horizStep (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (r : Coord Lx Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ horizStep Lx Ly N r = Pi.single (r.1 + 1, r.2) 1 - Pi.single r 1 := by
  ext s
  rw [G2_transpose_mulVec, Pi.sub_apply]
  have hL : ¬hEdge s = vEdge (r.1 + 1, r.2) := Sum.inl_ne_inr
  have hT : ¬hEdge (s.1, s.2 + 1) = vEdge (r.1 + 1, r.2) := Sum.inl_ne_inr
  have hR : vEdge (s.1 + 1, s.2) = vEdge (r.1 + 1, r.2) ↔ s = r := by
    simp only [Sum.inr.injEq, Prod.ext_iff, add_right_cancel_iff]
  have hB : vEdge s = vEdge (r.1 + 1, r.2) ↔ s = (r.1 + 1, r.2) := by
    simp only [Sum.inr.injEq]
  rw [horizStep_apply, horizStep_apply, horizStep_apply, horizStep_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hL),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hT)]
  simp only [hR, hB, Pi.single_apply]
  split_ifs <;> ring

/-- Action of `G2ᵀ` on `vertStep r` equals `e_{(r.1, r.2 + 1)} - e_r`. -/
theorem G2_transpose_mulVec_vertStep (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (r : Coord Lx Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ vertStep Lx Ly N r = Pi.single (r.1, r.2 + 1) 1 - Pi.single r 1 := by
  ext s
  rw [G2_transpose_mulVec, Pi.sub_apply]
  have hR : ¬vEdge (s.1 + 1, s.2) = hEdge (r.1, r.2 + 1) := Sum.inr_ne_inl
  have hB : ¬vEdge s = hEdge (r.1, r.2 + 1) := Sum.inr_ne_inl
  have hT : hEdge (s.1, s.2 + 1) = hEdge (r.1, r.2 + 1) ↔ s = r := by
    simp only [Sum.inl.injEq, Prod.ext_iff, add_right_cancel_iff]
  have hL : hEdge s = hEdge (r.1, r.2 + 1) ↔ s = (r.1, r.2 + 1) := by
    simp only [Sum.inl.injEq]
  rw [vertStep_apply, vertStep_apply, vertStep_apply, vertStep_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hR),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hB)]
  simp only [hT, hL, Pi.single_apply]
  split_ifs <;> ring

/-- Shortest cyclic horizontal edge-path vector from `(x₀, y₀)` to `(x₁, y₀)`. -/
def horizPathVec (Lx Ly N : ℕ) (x₀ x₁ : ZMod Lx) (y₀ : ZMod Ly) : Edge Lx Ly → ZMod N :=
  if (x₁ - x₀).val ≤ (x₀ - x₁).val then
    ∑ k ∈ Finset.range (x₁ - x₀).val, horizStep Lx Ly N (x₀ + k, y₀)
  else
    -∑ k ∈ Finset.range (x₀ - x₁).val, horizStep Lx Ly N (x₁ + k, y₀)

/-- Definitional expansion of `horizPathVec`. -/
theorem horizPathVec_def (Lx Ly N : ℕ) (x₀ x₁ : ZMod Lx) (y₀ : ZMod Ly) :
    horizPathVec Lx Ly N x₀ x₁ y₀ =
      if (x₁ - x₀).val ≤ (x₀ - x₁).val then
        ∑ k ∈ Finset.range (x₁ - x₀).val, horizStep Lx Ly N (x₀ + k, y₀)
      else
        -∑ k ∈ Finset.range (x₀ - x₁).val, horizStep Lx Ly N (x₁ + k, y₀) := by rfl

/-- Shortest cyclic vertical edge-path vector from `(x₀, y₀)` to `(x₀, y₁)`. -/
def vertPathVec (Lx Ly N : ℕ) (x₀ : ZMod Lx) (y₀ y₁ : ZMod Ly) : Edge Lx Ly → ZMod N :=
  if (y₁ - y₀).val ≤ (y₀ - y₁).val then
    ∑ k ∈ Finset.range (y₁ - y₀).val, vertStep Lx Ly N (x₀, y₀ + k)
  else
    -∑ k ∈ Finset.range (y₀ - y₁).val, vertStep Lx Ly N (x₀, y₁ + k)

/-- Definitional expansion of `vertPathVec`. -/
theorem vertPathVec_def (Lx Ly N : ℕ) (x₀ : ZMod Lx) (y₀ y₁ : ZMod Ly) :
    vertPathVec Lx Ly N x₀ y₀ y₁ =
      if (y₁ - y₀).val ≤ (y₀ - y₁).val then
        ∑ k ∈ Finset.range (y₁ - y₀).val, vertStep Lx Ly N (x₀, y₀ + k)
      else
        -∑ k ∈ Finset.range (y₀ - y₁).val, vertStep Lx Ly N (x₀, y₁ + k) := by rfl

/-- Explicit shortest Manhattan plaquette path vector `s_q` from `p` to `q`. -/
def plaqPathVec (Lx Ly N : ℕ) (p q : Coord Lx Ly) : Edge Lx Ly → ZMod N :=
  horizPathVec Lx Ly N p.1 q.1 p.2 + vertPathVec Lx Ly N q.1 p.2 q.2

/-- Definitional expansion of `plaqPathVec`. -/
theorem plaqPathVec_def (Lx Ly N : ℕ) (p q : Coord Lx Ly) :
    plaqPathVec Lx Ly N p q =
      horizPathVec Lx Ly N p.1 q.1 p.2 + vertPathVec Lx Ly N q.1 p.2 q.2 := by rfl

private lemma mulVec_sum_finset {ι κ R : Type*} [Fintype κ] [NonUnitalNonAssocSemiring R]
    (M : Matrix ι κ R) {α : Type*} (s : Finset α) (f : α → κ → R) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, (M *ᵥ f a) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Action of `G2ᵀ` on `horizPathVec x₀ x₁ y₀` equals `e_{(x₁, y₀)} - e_{(x₀, y₀)}`. -/
theorem G2_transpose_mulVec_horizPathVec (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (x₀ x₁ : ZMod Lx) (y₀ : ZMod Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ horizPathVec Lx Ly N x₀ x₁ y₀ =
      Pi.single (x₁, y₀) 1 - Pi.single (x₀, y₀) 1 := by
  have hseg (a : ZMod Lx) (n : ℕ) :
      (G2 Lx Ly N)ᵀ *ᵥ (∑ k ∈ Finset.range n, horizStep Lx Ly N (a + k, y₀)) =
        Pi.single (a + (n : ZMod Lx), y₀) 1 - Pi.single (a, y₀) 1 := by
    rw [mulVec_sum_finset]
    have hcongr :
        ∑ k ∈ Finset.range n, (G2 Lx Ly N)ᵀ *ᵥ horizStep Lx Ly N (a + k, y₀) =
          ∑ k ∈ Finset.range n,
            (Pi.single (a + ((k + 1 : ℕ) : ZMod Lx), y₀) (1 : ZMod N) -
              Pi.single (a + (k : ZMod Lx), y₀) 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [G2_transpose_mulVec_horizStep]
      congr 2; ext <;> simp [add_assoc]
    rw [hcongr]
    have htel := Finset.sum_range_sub
      (fun k ↦ (Pi.single (a + (k : ZMod Lx), y₀) (1 : ZMod N) : Coord Lx Ly → ZMod N)) n
    simpa only [Nat.cast_zero, add_zero] using htel
  rw [horizPathVec_def]
  split_ifs
  · rw [hseg x₀ (x₁ - x₀).val, ZMod.natCast_zmod_val, add_sub_cancel]
  · rw [Matrix.mulVec_neg, hseg x₁ (x₀ - x₁).val, ZMod.natCast_zmod_val, add_sub_cancel, neg_sub]

/-- Action of `G2ᵀ` on `vertPathVec x₀ y₀ y₁` equals `e_{(x₀, y₁)} - e_{(x₀, y₀)}`. -/
theorem G2_transpose_mulVec_vertPathVec (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (x₀ : ZMod Lx) (y₀ y₁ : ZMod Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ vertPathVec Lx Ly N x₀ y₀ y₁ =
      Pi.single (x₀, y₁) 1 - Pi.single (x₀, y₀) 1 := by
  have hseg (a : ZMod Ly) (n : ℕ) :
      (G2 Lx Ly N)ᵀ *ᵥ (∑ k ∈ Finset.range n, vertStep Lx Ly N (x₀, a + k)) =
        Pi.single (x₀, a + (n : ZMod Ly)) 1 - Pi.single (x₀, a) 1 := by
    rw [mulVec_sum_finset]
    have hcongr :
        ∑ k ∈ Finset.range n, (G2 Lx Ly N)ᵀ *ᵥ vertStep Lx Ly N (x₀, a + k) =
          ∑ k ∈ Finset.range n,
            (Pi.single (x₀, a + ((k + 1 : ℕ) : ZMod Ly)) (1 : ZMod N) -
              Pi.single (x₀, a + (k : ZMod Ly)) 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [G2_transpose_mulVec_vertStep]
      congr 2; ext <;> simp [add_assoc]
    rw [hcongr]
    have htel := Finset.sum_range_sub
      (fun k ↦ (Pi.single (x₀, a + (k : ZMod Ly)) (1 : ZMod N) : Coord Lx Ly → ZMod N)) n
    simpa only [Nat.cast_zero, add_zero] using htel
  rw [vertPathVec_def]
  split_ifs
  · rw [hseg y₀ (y₁ - y₀).val, ZMod.natCast_zmod_val, add_sub_cancel]
  · rw [Matrix.mulVec_neg, hseg y₁ (y₀ - y₁).val, ZMod.natCast_zmod_val, add_sub_cancel, neg_sub]

/-- Coboundary identity `(G2 Lx Ly N)ᵀ *ᵥ plaqPathVec Lx Ly N p q = Pi.single q 1 - Pi.single p 1`
(L2156). -/
theorem G2_transpose_mulVec_plaqPathVec (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (p q : Coord Lx Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ plaqPathVec Lx Ly N p q = Pi.single q 1 - Pi.single p 1 := by
  rw [plaqPathVec_def, Matrix.mulVec_add, G2_transpose_mulVec_horizPathVec,
    G2_transpose_mulVec_vertPathVec]
  ext s
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private lemma two_mul_zmod_val_cast {L : ℕ} (m : ℕ) :
    ((2 * ((m : ZMod L).val) : ℕ) : ZMod (2 * L)) = ((2 * m : ℕ) : ZMod (2 * L)) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

private lemma two_mul_add_val_cast {L : ℕ} [NeZero L] (x₀ : ZMod L) (m : ℕ) :
    ((2 * (x₀ + (m : ZMod L)).val : ℕ) : ZMod (2 * L)) =
      ((2 * x₀.val + 2 * m : ℕ) : ZMod (2 * L)) := by
  rw [show x₀ + (m : ZMod L) = ((x₀.val + m : ℕ) : ZMod L) by
      rw [Nat.cast_add, ZMod.natCast_zmod_val],
    two_mul_zmod_val_cast, Nat.mul_add]

private lemma cycDist_add_natCast {L : ℕ} [NeZero L] (a : ZMod L) {d : ℕ} (hd : 2 * d ≤ L) :
    cycDist L a (a + (d : ZMod L)) = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp
  have hL : 0 < L := NeZero.pos L
  have hdL : d < L := by omega
  have hne : (d : ZMod L) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hdL, ZMod.val_zero] at this
    omega
  have hn := ZMod.neg_val (d : ZMod L)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ZMod.val_natCast_of_lt hdL] at hn
  rw [cycDist_def, show (a + (d : ZMod L)) - a = (d : ZMod L) by ring,
    show a - (a + (d : ZMod L)) = -(d : ZMod L) by ring,
    ZMod.val_natCast_of_lt hdL, hn]
  omega

private lemma cycDist_segment_step_left {L : ℕ} [NeZero L] (x₀ : ZMod L) {n k : ℕ}
    (hk : k < n) (hn : 2 * n ≤ L) :
    cycDist (2 * L) ((2 * x₀.val + 1 : ℕ) : ZMod (2 * L))
      ((2 * (x₀ + ((k + 1 : ℕ) : ZMod L)).val : ℕ) : ZMod (2 * L)) ≤ 2 * n := by
  have heq : ((2 * (x₀ + ((k + 1 : ℕ) : ZMod L)).val : ℕ) : ZMod (2 * L)) =
      ((2 * x₀.val + 1 : ℕ) : ZMod (2 * L)) + ((2 * k + 1 : ℕ) : ZMod (2 * L)) := by
    rw [two_mul_add_val_cast, ← Nat.cast_add]
    congr 1; omega
  rw [heq, cycDist_add_natCast _ (by omega)]
  omega

private lemma cycDist_segment_step_right {L : ℕ} [NeZero L] (x₀ : ZMod L) {n k : ℕ}
    (hk : k < n) (hn : 2 * n ≤ L) :
    cycDist (2 * L) ((2 * (x₀ + (n : ZMod L)).val + 1 : ℕ) : ZMod (2 * L))
      ((2 * (x₀ + ((k + 1 : ℕ) : ZMod L)).val : ℕ) : ZMod (2 * L)) ≤ 2 * n := by
  have h1 : ((2 * (x₀ + (n : ZMod L)).val + 1 : ℕ) : ZMod (2 * L)) =
      ((2 * x₀.val + 2 * n + 1 : ℕ) : ZMod (2 * L)) := by
    rw [Nat.cast_add, two_mul_add_val_cast x₀ n, ← Nat.cast_add]
  have h2 : ((2 * (x₀ + ((k + 1 : ℕ) : ZMod L)).val : ℕ) : ZMod (2 * L)) +
      ((2 * (n - 1 - k) + 1 : ℕ) : ZMod (2 * L)) =
      ((2 * x₀.val + 2 * n + 1 : ℕ) : ZMod (2 * L)) := by
    rw [two_mul_add_val_cast x₀ (k + 1), ← Nat.cast_add]
    congr 1; omega
  rw [h1, ← h2, cycDist_comm, cycDist_add_natCast _ (by omega)]
  omega

/-- Distance bound for edges in the support of `horizPathVec`. -/
theorem horizPathVec_locality {Lx Ly N : ℕ} [NeZero Lx]
    (x₀ x₁ : ZMod Lx) (y₀ : ZMod Ly) {e : Edge Lx Ly}
    (he : horizPathVec Lx Ly N x₀ x₁ y₀ e ≠ 0) :
    siteDist (Site.edge e) (Site.plaq (x₀, y₀)) ≤ 2 * cycDist Lx x₀ x₁ := by
  rw [horizPathVec_def] at he
  split_ifs at he with hle
  · rw [Finset.sum_apply] at he
    obtain ⟨k, hk, hstep⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_range] at hk
    have hed : e = vEdge (x₀ + ((k + 1 : ℕ) : ZMod Lx), y₀) := by
      by_contra hne
      have hne' : e ≠ vEdge ((x₀ + (k : ZMod Lx), y₀).1 + 1, (x₀ + (k : ZMod Lx), y₀).2) := by
        intro h
        exact hne (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h)
      exact hstep (by rw [horizStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne')])
    subst hed
    have hcd : cycDist Lx x₀ x₁ = (x₁ - x₀).val := by
      rw [cycDist_def, min_eq_right hle]
    have hn : 2 * (x₁ - x₀).val ≤ Lx := by
      have := cycDist_le_half Lx x₀ x₁
      omega
    rw [siteDist_comm, siteDist_def, siteFine_plaq, siteFine_vEdge, cycDist_self, add_zero, hcd]
    exact cycDist_segment_step_left x₀ hk hn
  · rw [Pi.neg_apply, neg_ne_zero, Finset.sum_apply] at he
    obtain ⟨k, hk, hstep⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_range] at hk
    have hed : e = vEdge (x₁ + ((k + 1 : ℕ) : ZMod Lx), y₀) := by
      by_contra hne
      have hne' : e ≠ vEdge ((x₁ + (k : ZMod Lx), y₀).1 + 1, (x₁ + (k : ZMod Lx), y₀).2) := by
        intro h
        exact hne (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h)
      exact hstep (by rw [horizStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne')])
    subst hed
    have hcd : cycDist Lx x₀ x₁ = (x₀ - x₁).val := by
      rw [cycDist_def, min_eq_left (Nat.le_of_not_ge hle)]
    have hn : 2 * (x₀ - x₁).val ≤ Lx := by
      have := cycDist_le_half Lx x₀ x₁
      omega
    rw [siteDist_comm, siteDist_def, siteFine_plaq, siteFine_vEdge, cycDist_self, add_zero, hcd]
    have hstep_r := cycDist_segment_step_right x₁ hk hn
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at hstep_r

/-- Distance bound for edges in the support of `vertPathVec`. -/
theorem vertPathVec_locality {Lx Ly N : ℕ} [NeZero Ly]
    (x₀ : ZMod Lx) (y₀ y₁ : ZMod Ly) {e : Edge Lx Ly}
    (he : vertPathVec Lx Ly N x₀ y₀ y₁ e ≠ 0) :
    siteDist (Site.edge e) (Site.plaq (x₀, y₀)) ≤ 2 * cycDist Ly y₀ y₁ := by
  rw [vertPathVec_def] at he
  split_ifs at he with hle
  · rw [Finset.sum_apply] at he
    obtain ⟨k, hk, hstep⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_range] at hk
    have hed : e = hEdge (x₀, y₀ + ((k + 1 : ℕ) : ZMod Ly)) := by
      by_contra hne
      have hne' : e ≠ hEdge ((x₀, y₀ + (k : ZMod Ly)).1, (x₀, y₀ + (k : ZMod Ly)).2 + 1) := by
        intro h
        exact hne (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h)
      exact hstep (by rw [vertStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne')])
    subst hed
    have hcd : cycDist Ly y₀ y₁ = (y₁ - y₀).val := by
      rw [cycDist_def, min_eq_right hle]
    have hn : 2 * (y₁ - y₀).val ≤ Ly := by
      have := cycDist_le_half Ly y₀ y₁
      omega
    rw [siteDist_comm, siteDist_def, siteFine_plaq, siteFine_hEdge, cycDist_self, zero_add, hcd]
    exact cycDist_segment_step_left y₀ hk hn
  · rw [Pi.neg_apply, neg_ne_zero, Finset.sum_apply] at he
    obtain ⟨k, hk, hstep⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_range] at hk
    have hed : e = hEdge (x₀, y₁ + ((k + 1 : ℕ) : ZMod Ly)) := by
      by_contra hne
      have hne' : e ≠ hEdge ((x₀, y₁ + (k : ZMod Ly)).1, (x₀, y₁ + (k : ZMod Ly)).2 + 1) := by
        intro h
        exact hne (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h)
      exact hstep (by rw [vertStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne')])
    subst hed
    have hcd : cycDist Ly y₀ y₁ = (y₀ - y₁).val := by
      rw [cycDist_def, min_eq_left (Nat.le_of_not_ge hle)]
    have hn : 2 * (y₀ - y₁).val ≤ Ly := by
      have := cycDist_le_half Ly y₀ y₁
      omega
    rw [siteDist_comm, siteDist_def, siteFine_plaq, siteFine_hEdge, cycDist_self, zero_add, hcd]
    have hstep_r := cycDist_segment_step_right y₁ hk hn
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at hstep_r

/-- Distance bound for edges in the support of `plaqPathVec p q`. -/
theorem plaqPathVec_locality {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (p q : Coord Lx Ly) {e : Edge Lx Ly} (he : plaqPathVec Lx Ly N p q e ≠ 0) :
    siteDist (Site.edge e) (Site.plaq p) ≤ siteDist (Site.plaq p) (Site.plaq q) := by
  rw [plaqPathVec_def, Pi.add_apply] at he
  rw [siteDist_plaq_plaq]
  by_cases hh : horizPathVec Lx Ly N p.1 q.1 p.2 e ≠ 0
  · exact (horizPathVec_locality p.1 q.1 p.2 hh).trans (by omega)
  · have hv : vertPathVec Lx Ly N q.1 p.2 q.2 e ≠ 0 := by
      intro h0
      exact he (by rw [not_ne_iff.mp hh, h0, add_zero])
    have h1 := vertPathVec_locality q.1 p.2 q.2 hv
    have h2 : siteDist (Site.plaq (q.1, p.2)) (Site.plaq p) = 2 * cycDist Lx p.1 q.1 := by
      rw [siteDist_plaq_plaq, cycDist_self, add_zero, cycDist_comm]
    exact (siteDist_triangle (Site.edge e) (Site.plaq (q.1, p.2)) (Site.plaq p)).trans
      (by omega)

/-- Relaxed `+ 1` distance bound for edges in the support of `plaqPathVec p q`. -/
theorem plaqPathVec_locality_succ {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (p q : Coord Lx Ly) {e : Edge Lx Ly} (he : plaqPathVec Lx Ly N p q e ≠ 0) :
    siteDist (Site.edge e) (Site.plaq p) ≤ siteDist (Site.plaq p) (Site.plaq q) + 1 :=
  Nat.le_succ_of_le (plaqPathVec_locality p q he)

/-- Plaquette-to-edge lifting matrix `H : C_1 → C_2` with `p`-th row `∑ q, (F - 1)_{p, q} s_q`. -/
def basisChangeLift (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    Matrix (Coord Lx Ly) (Edge Lx Ly) (ZMod N) :=
  Matrix.of fun p e ↦ ∑ q : Coord Lx Ly, (F - 1) p q * plaqPathVec Lx Ly N p q e

/-- Definitional expansion of `basisChangeLift`. -/
theorem basisChangeLift_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    basisChangeLift Lx Ly N F =
      Matrix.of fun p e ↦ ∑ q : Coord Lx Ly, (F - 1) p q * plaqPathVec Lx Ly N p q e := by rfl

/-- Entrywise evaluation of `basisChangeLift`. -/
@[simp] theorem basisChangeLift_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) (p : Coord Lx Ly) (e : Edge Lx Ly) :
    basisChangeLift Lx Ly N F p e =
      ∑ q : Coord Lx Ly, (F - 1) p q * plaqPathVec Lx Ly N p q e := by rfl

/-- Fundamental lifting identity `H * G2 = F - 1` whenever `F *ᵥ 1 = 1` (L2177). -/
theorem basisChangeLift_mul_G2 (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N))
    (hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    basisChangeLift Lx Ly N F * G2 Lx Ly N = F - 1 := by
  ext p q
  have hrow_sum : ∑ q' : Coord Lx Ly, (F - 1) p q' = 0 := by
    have hp := congr_fun hF_ones p
    simp only [Matrix.mulVec, dotProduct, mul_one] at hp
    simp only [Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, hp]
    rw [Finset.sum_ite_eq Finset.univ p (fun _ ↦ (1 : ZMod N)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ p) h), sub_self]
  calc (basisChangeLift Lx Ly N F * G2 Lx Ly N) p q
      = ∑ e : Edge Lx Ly,
          (∑ q' : Coord Lx Ly, (F - 1) p q' * plaqPathVec Lx Ly N p q' e) * G2 Lx Ly N e q := by
        simp [Matrix.mul_apply]
    _ = ∑ q' : Coord Lx Ly,
          (F - 1) p q' * ((G2 Lx Ly N)ᵀ *ᵥ plaqPathVec Lx Ly N p q') q := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [← Finset.mul_sum]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    _ = ∑ q' : Coord Lx Ly,
          (F - 1) p q' *
            ((Pi.single q' (1 : ZMod N) : Coord Lx Ly → ZMod N) q -
              (Pi.single p (1 : ZMod N) : Coord Lx Ly → ZMod N) q) := by
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [G2_transpose_mulVec_plaqPathVec, Pi.sub_apply]
    _ = (∑ q' : Coord Lx Ly,
          (F - 1) p q' * (Pi.single q' (1 : ZMod N) : Coord Lx Ly → ZMod N) q) -
          (∑ q' : Coord Lx Ly, (F - 1) p q') *
            (Pi.single p (1 : ZMod N) : Coord Lx Ly → ZMod N) q := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = (F - 1) p q := by
        rw [hrow_sum, zero_mul, sub_zero]
        rw [Finset.sum_eq_single q
          (fun q' _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)])
          (fun h ↦ absurd (Finset.mem_univ q) h)]
        simp

/-- Locality of `basisChangeLift`: if `H p e ≠ 0`, then `siteDist (edge e) (plaq p) ≤ R + 1`. -/
theorem basisChangeLift_locality {Lx Ly N R : ℕ} [NeZero Lx] [NeZero Ly]
    {F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)} (hF_loc : IsLocalOpMap R F)
    {p : Coord Lx Ly} {e : Edge Lx Ly} (he : basisChangeLift Lx Ly N F p e ≠ 0) :
    siteDist (Site.edge e) (Site.plaq p) ≤ R + 1 := by
  rw [basisChangeLift_apply] at he
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : (F - 1) p q ≠ 0 := left_ne_zero_of_mul hq
  have h2 : plaqPathVec Lx Ly N p q e ≠ 0 := right_ne_zero_of_mul hq
  have hd : siteDist (Site.edge e) (Site.plaq p) ≤ siteDist (Site.plaq p) (Site.plaq q) :=
    plaqPathVec_locality p q h2
  by_cases hpq : p = q
  · subst hpq
    simp only [siteDist_self, nonpos_iff_eq_zero] at hd
    omega
  · have hFpq : F p q ≠ 0 := by
      simpa [Matrix.sub_apply, Matrix.one_apply, hpq] using h1
    exact hd.trans (((isLocalOpMap_def R F).mp hF_loc p q hFpq).trans (Nat.le_succ R))

end PlaquettePathLifting

/-! ## 2. Local stabilizer basis change (Lemmas 3 and 2) -/

section LocalStabilizerBasisChange

/-- Edge transformation `T = 1 + G2 * H` lifting a plaquette basis change `F` (L2183). -/
def basisChangeEdgeMap (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N) :=
  1 + G2 Lx Ly N * basisChangeLift Lx Ly N F

/-- Definitional expansion of `basisChangeEdgeMap`. -/
theorem basisChangeEdgeMap_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    basisChangeEdgeMap Lx Ly N F = 1 + G2 Lx Ly N * basisChangeLift Lx Ly N F := by rfl

/-- Inverse edge transformation `T⁻¹ = 1 - G2 * Finv * H` (L2205). -/
def basisChangeEdgeInvMap (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N) :=
  1 - G2 Lx Ly N * Finv * basisChangeLift Lx Ly N F

/-- Definitional expansion of `basisChangeEdgeInvMap`. -/
theorem basisChangeEdgeInvMap_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    basisChangeEdgeInvMap Lx Ly N F Finv =
      1 - G2 Lx Ly N * Finv * basisChangeLift Lx Ly N F := by rfl

/-- Right inverse identity `T * T⁻¹ = 1` (L2210–2214). -/
theorem basisChangeEdgeMap_mul_inv (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N))
    (hFF : F * Finv = 1) (hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    basisChangeEdgeMap Lx Ly N F * basisChangeEdgeInvMap Lx Ly N F Finv = 1 := by
  set G := G2 Lx Ly N
  set H := basisChangeLift Lx Ly N F
  have hHG : H * G = F - 1 := basisChangeLift_mul_G2 Lx Ly N F hF_ones
  have hterm : G * H * (G * Finv * H) = G * H - G * Finv * H := by
    calc G * H * (G * Finv * H)
        = G * ((H * G) * Finv) * H := by simp only [Matrix.mul_assoc]
      _ = G * ((F - 1) * Finv) * H := by rw [hHG]
      _ = G * (F * Finv - 1 * Finv) * H := by rw [Matrix.sub_mul]
      _ = G * (1 - Finv) * H := by rw [hFF, Matrix.one_mul]
      _ = G * H - G * Finv * H := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hmul : (1 + G * H) * (1 - G * Finv * H) = 1 := by
    calc (1 + G * H) * (1 - G * Finv * H)
        = 1 + G * H - G * Finv * H - G * H * (G * Finv * H) := by noncomm_ring
      _ = 1 + G * H - G * Finv * H - (G * H - G * Finv * H) := by rw [hterm]
      _ = 1 := by abel
  exact hmul

/-- Left inverse identity `T⁻¹ * T = 1`. -/
theorem basisChangeEdgeInvMap_mul (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N))
    (hFinvF : Finv * F = 1) (hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    basisChangeEdgeInvMap Lx Ly N F Finv * basisChangeEdgeMap Lx Ly N F = 1 := by
  set G := G2 Lx Ly N
  set H := basisChangeLift Lx Ly N F
  have hHG : H * G = F - 1 := basisChangeLift_mul_G2 Lx Ly N F hF_ones
  have hterm : G * Finv * H * (G * H) = G * H - G * Finv * H := by
    calc G * Finv * H * (G * H)
        = G * (Finv * (H * G)) * H := by simp only [Matrix.mul_assoc]
      _ = G * (Finv * (F - 1)) * H := by rw [hHG]
      _ = G * (Finv * F - Finv * 1) * H := by rw [Matrix.mul_sub]
      _ = G * (1 - Finv) * H := by rw [hFinvF, Matrix.mul_one]
      _ = G * H - G * Finv * H := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hmul : (1 - G * Finv * H) * (1 + G * H) = 1 := by
    calc (1 - G * Finv * H) * (1 + G * H)
        = 1 - G * Finv * H + G * H - G * Finv * H * (G * H) := by noncomm_ring
      _ = 1 - G * Finv * H + G * H - (G * H - G * Finv * H) := by rw [hterm]
      _ = 1 := by abel
  exact hmul

/-- Intertwining identity `T * G2 = G2 * F` (L2187–2190). -/
theorem basisChangeEdgeMap_mul_G2 (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N))
    (hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    basisChangeEdgeMap Lx Ly N F * G2 Lx Ly N = G2 Lx Ly N * F := by
  rw [basisChangeEdgeMap_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    basisChangeLift_mul_G2 Lx Ly N F hF_ones, Matrix.mul_sub, Matrix.mul_one]
  abel

/-- Vertex-stabilizer invariance identity `(T⁻¹)ᵀ * G1 = G1` (L2194–2200). -/
theorem basisChangeEdgeInvMap_transpose_mul_G1 (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    (basisChangeEdgeInvMap Lx Ly N F Finv)ᵀ * G1 Lx Ly N = G1 Lx Ly N := by
  rw [basisChangeEdgeInvMap_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
    Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, G2_transpose_mul_G1, Matrix.mul_zero, Matrix.mul_zero, sub_zero]

/-- Locality of `T = 1 + G2 * H` with range `2 * R + 2`. -/
theorem isLocalEdgeMap_basisChangeEdgeMap {Lx Ly N R : ℕ} [NeZero Lx] [NeZero Ly]
    {F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)} (hF_loc : IsLocalOpMap R F) :
    IsLocalEdgeMap (2 * R + 2) (basisChangeEdgeMap Lx Ly N F) := by
  rw [isLocalEdgeMap_def]
  intro e₁ e₂ hne
  rw [basisChangeEdgeMap_def, Matrix.add_apply] at hne
  by_cases h1 : (1 : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N)) e₁ e₂ ≠ 0
  · have heq : e₁ = e₂ := by
      by_contra h
      exact h1 (by simp [h])
    subst heq
    simp
  · have hGH : (G2 Lx Ly N * basisChangeLift Lx Ly N F) e₁ e₂ ≠ 0 := by
      intro h0
      exact hne (by rw [not_ne_iff.mp h1, h0, add_zero])
    rw [Matrix.mul_apply] at hGH
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hGH
    have hd1 : siteDist (Site.edge e₁) (Site.plaq p) ≤ 1 :=
      G2_locality Lx Ly N (left_ne_zero_of_mul hp)
    have hd2 : siteDist (Site.plaq p) (Site.edge e₂) ≤ R + 1 := by
      rw [siteDist_comm]
      exact basisChangeLift_locality hF_loc (right_ne_zero_of_mul hp)
    exact (siteDist_triangle (Site.edge e₁) (Site.plaq p) (Site.edge e₂)).trans (by omega)

/-- Locality of `T⁻¹ = 1 - G2 * Finv * H` with range `2 * R + 2`. -/
theorem isLocalEdgeMap_basisChangeEdgeInvMap {Lx Ly N R : ℕ} [NeZero Lx] [NeZero Ly]
    {F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)}
    (hF_loc : IsLocalOpMap R F) (hFinv_loc : IsLocalOpMap R Finv) :
    IsLocalEdgeMap (2 * R + 2) (basisChangeEdgeInvMap Lx Ly N F Finv) := by
  rw [isLocalEdgeMap_def]
  intro e₁ e₂ hne
  rw [basisChangeEdgeInvMap_def, Matrix.sub_apply] at hne
  by_cases h1 : (1 : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N)) e₁ e₂ ≠ 0
  · have heq : e₁ = e₂ := by
      by_contra h
      exact h1 (by simp [h])
    subst heq
    simp
  · have hGFH : (G2 Lx Ly N * Finv * basisChangeLift Lx Ly N F) e₁ e₂ ≠ 0 := by
      intro h0
      exact hne (by rw [not_ne_iff.mp h1, h0, sub_zero])
    rw [Matrix.mul_apply] at hGFH
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hGFH
    have hGF : (G2 Lx Ly N * Finv) e₁ q ≠ 0 := left_ne_zero_of_mul hq
    have hH : basisChangeLift Lx Ly N F q e₂ ≠ 0 := right_ne_zero_of_mul hq
    rw [Matrix.mul_apply] at hGF
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hGF
    have hd1 : siteDist (Site.edge e₁) (Site.plaq p) ≤ 1 :=
      G2_locality Lx Ly N (left_ne_zero_of_mul hp)
    have hd2 : siteDist (Site.plaq p) (Site.plaq q) ≤ R :=
      (isLocalOpMap_def R Finv).mp hFinv_loc p q (right_ne_zero_of_mul hp)
    have hd3 : siteDist (Site.plaq q) (Site.edge e₂) ≤ R + 1 := by
      rw [siteDist_comm]
      exact basisChangeLift_locality hF_loc hH
    have hd12 : siteDist (Site.edge e₁) (Site.plaq q) ≤ 1 + R :=
      (siteDist_triangle (Site.edge e₁) (Site.plaq p) (Site.plaq q)).trans (by omega)
    exact (siteDist_triangle (Site.edge e₁) (Site.plaq q) (Site.edge e₂)).trans (by omega)

/-- Lemma 3 (Local stabilizer basis change over `\mathbb{Z}_N`,
`lem:ZN-local-stabilizer-basis-change`, L1302–1312 & Appendix B): any locality-preserving,
locally invertible `\mathbb{Z}_N`-linear transformation `F` on plaquette stabilizers satisfying
`F *ᵥ 1 = 1` is implemented by a range-`(2 * R + 2)` locality-preserving CSS Clifford unitary `V`
that fixes every vertex stabilizer `A_v^{(1)}` and maps `B(b)` to `B(F *ᵥ b)`. -/
theorem lemma_3_local_stabilizer_basis_change_ZN {Lx Ly N R : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero N]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N))
    (hFF : F * Finv = 1) (hFinvF : Finv * F = 1)
    (hF_loc : IsLocalOpMap R F) (hFinv_loc : IsLocalOpMap R Finv)
    (hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    ∃ V : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ,
      IsLocalClifford (2 * R + 2) V ∧
      (∀ v : Coord Lx Ly, V.1 * starOp Lx Ly N v 1 * V.1ᴴ = starOp Lx Ly N v 1) ∧
      (∀ b : Coord Lx Ly → ZMod N,
        V.1 * plaqFamily Lx Ly N b * V.1ᴴ = plaqFamily Lx Ly N (F *ᵥ b)) := by
  let T := basisChangeEdgeMap Lx Ly N F
  let Tinv := basisChangeEdgeInvMap Lx Ly N F Finv
  have h1 : T * Tinv = 1 := basisChangeEdgeMap_mul_inv Lx Ly N F Finv hFF hF_ones
  have h2 : Tinv * T = 1 := basisChangeEdgeInvMap_mul Lx Ly N F Finv hFinvF hF_ones
  refine ⟨cssPermUnitary T Tinv h1 h2, ?_, ?_, ?_⟩
  · exact isLocalClifford_cssPermUnitary T Tinv h1 h2
      (isLocalEdgeMap_basisChangeEdgeMap hF_loc)
      (isLocalEdgeMap_basisChangeEdgeInvMap hF_loc hFinv_loc)
  · intro v
    rw [starOp_def, one_smul, ← G1_mulVec_single, cssPermUnitary_conj_pauliZX,
      Matrix.mulVec_zero, Matrix.mulVec_mulVec, basisChangeEdgeInvMap_transpose_mul_G1,
      G1_mulVec_single, ← one_smul (ZMod N) (starVec Lx Ly N v), ← starOp_def]
  · intro b
    rw [plaqFamily_def, cssPermUnitary_conj_pauliZX, Matrix.mulVec_zero, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, basisChangeEdgeMap_mul_G2 Lx Ly N F hF_ones, ← Matrix.mulVec_mulVec,
      ← plaqFamily_def]

/-- Lemma 2 (Local stabilizer basis change over `\mathbb{Z}_2`,
`lem:local-stabilizer-basis-change`, L830–844): specialization of
`lemma_3_local_stabilizer_basis_change_ZN` to `N = 2`. -/
theorem lemma_2_local_stabilizer_basis_change_Z2 {Lx Ly R : ℕ}
    [NeZero Lx] [NeZero Ly]
    (F Finv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod 2))
    (hFF : F * Finv = 1) (hFinvF : Finv * F = 1)
    (hF_loc : IsLocalOpMap R F) (hFinv_loc : IsLocalOpMap R Finv)
    (hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    ∃ V : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ,
      IsLocalClifford (2 * R + 2) V ∧
      (∀ v : Coord Lx Ly, V.1 * starOp Lx Ly 2 v 1 * V.1ᴴ = starOp Lx Ly 2 v 1) ∧
      (∀ b : Coord Lx Ly → ZMod 2,
        V.1 * plaqFamily Lx Ly 2 b * V.1ᴴ = plaqFamily Lx Ly 2 (F *ᵥ b)) :=
  lemma_3_local_stabilizer_basis_change_ZN F Finv hFF hFinvF hF_loc hFinv_loc hF_ones

end LocalStabilizerBasisChange

/-! ## 3. General-to-diagonal reduction -/

section GeneralToDiagonalReduction

private lemma unitary_conjTranspose_mul_self_bc {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : U.1ᴴ * U.1 = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose_self_bc {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2

private lemma unitary_inv_coe_bc {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : (U⁻¹).1 = U.1ᴴ := by
  rw [← Matrix.mul_one ((U⁻¹).1), ← unitary_mul_conjTranspose_self_bc U, ← Matrix.mul_assoc,
    ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]

private lemma unitary_conj_mul_bc {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (A B : Matrix α α ℂ) :
    U.1 * (A * B) * U.1ᴴ = (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) := by
  rw [show (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) = U.1 * A * (U.1ᴴ * U.1) * B * U.1ᴴ by
    simp only [Matrix.mul_assoc], unitary_conjTranspose_mul_self_bc, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

private lemma unitary_conj_twice_eq_self {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) {c : ℂ} (hc : U.1 ^ 2 = c • 1) (M : Matrix α α ℂ) :
    U.1 * (U.1 * M * U.1ᴴ) * U.1ᴴ = M := by
  have hUU : U.1 * U.1 = c • 1 := by simpa [sq] using hc
  have hunit : (U.1 * U.1) * (U.1 * U.1)ᴴ = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.1 U.1ᴴ U.1ᴴ,
      unitary_mul_conjTranspose_self_bc, Matrix.one_mul, unitary_mul_conjTranspose_self_bc]
  have hcc : (c * star c) • (1 : Matrix α α ℂ) = 1 := by
    calc (c * star c) • (1 : Matrix α α ℂ)
        = (c • (1 : Matrix α α ℂ)) * (star c • (1 : Matrix α α ℂ)) := by
          rw [smul_mul_smul_comm, Matrix.one_mul]
      _ = (U.1 * U.1) * (U.1 * U.1)ᴴ := by
          rw [hUU, conjTranspose_smul, conjTranspose_one]
      _ = 1 := hunit
  calc U.1 * (U.1 * M * U.1ᴴ) * U.1ᴴ
      = (U.1 * U.1) * M * (U.1 * U.1)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (c • (1 : Matrix α α ℂ)) * M * (star c • (1 : Matrix α α ℂ)) := by
        rw [hUU, conjTranspose_smul, conjTranspose_one]
    _ = (c * star c) • M := by
        rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul,
          mul_comm (star c) c]
    _ = ((c * star c) • (1 : Matrix α α ℂ)) * M := by
        rw [smul_mul_assoc, Matrix.one_mul]
    _ = M := by rw [hcc, Matrix.one_mul]

private lemma unitary_conj_isProportionalToId_sq {α : Type*} [Fintype α] [DecidableEq α]
    (V U : Matrix.unitaryGroup α ℂ) (hsq : IsProportionalToId (U.1 ^ 2)) :
    IsProportionalToId ((V⁻¹ * U * V).1 ^ 2) := by
  rw [isProportionalToId_def] at hsq ⊢
  rcases hsq with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hUhat : (V⁻¹ * U * V).1 = V.1ᴴ * U.1 * V.1 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, unitary_inv_coe_bc]
  rw [sq, hUhat]
  calc (V.1ᴴ * U.1 * V.1) * (V.1ᴴ * U.1 * V.1)
      = V.1ᴴ * (U.1 * (V.1 * V.1ᴴ) * U.1) * V.1 := by simp only [Matrix.mul_assoc]
    _ = V.1ᴴ * (U.1 ^ 2) * V.1 := by
        rw [unitary_mul_conjTranspose_self_bc, Matrix.mul_one, ← sq]
    _ = c • (V.1ᴴ * V.1) := by
        rw [hc, mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
    _ = c • 1 := by rw [unitary_conjTranspose_mul_self_bc]

/-- General-to-diagonal reduction over `\mathbb{Z}_N` (L1318–1336): any range-`R`
`\mathbb{Z}_N` $e$-$m$ exchanging symmetry `U` satisfying `U^2 ∝ I` can be conjugated by a
local CSS Clifford unitary `V` into a diagonal `\mathbb{Z}_N` $e$-$m$ exchange
`Uhat = V⁻¹ * U * V` of range `5 * R + 4` still satisfying `Uhat^2 ∝ I`. -/
theorem reduce_ZNEMSymmetry_to_diagonal {Lx Ly N R : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero N]
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsZNEMSymmetry R U) (hsq : IsProportionalToId (U.1 ^ 2)) :
    ∃ Uhat : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ,
      IsDiagonalZNEMExchange (5 * R + 4) Uhat ∧ IsProportionalToId (Uhat.1 ^ 2) := by
  rw [isZNEMSymmetry_def] at hU
  rcases hU with ⟨hU_loc, F, Finv, _, _, hFF, hFinvF, _, _, hF_loc, hFinv_loc, _, _,
    hF_ones, _, hU_star, _⟩
  obtain ⟨V, hV_loc, hV_star, hV_plaq⟩ :=
    lemma_3_local_stabilizer_basis_change_ZN F Finv hFF hFinvF hF_loc hFinv_loc hF_ones
  let Uhat : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ := V⁻¹ * U * V
  have hUhat_sq : IsProportionalToId (Uhat.1 ^ 2) :=
    unitary_conj_isProportionalToId_sq V U hsq
  obtain ⟨c, hc⟩ := (isProportionalToId_def _).mp hUhat_sq
  have hUhat_coe : Uhat.1 = V.1ᴴ * U.1 * V.1 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, unitary_inv_coe_bc]
  have hUhat_conjTranspose : Uhat.1ᴴ = V.1ᴴ * U.1ᴴ * V.1 := by
    rw [hUhat_coe, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hconj_star (v : Coord Lx Ly) :
      Uhat.1 * starOp Lx Ly N v 1 * Uhat.1ᴴ = plaqOp Lx Ly N v (-1) := by
    have hV_plaq_inv :
        V.1ᴴ * plaqFamily Lx Ly N (F *ᵥ Pi.single v 1) * V.1 =
          plaqFamily Lx Ly N (Pi.single v 1) := by
      rw [← hV_plaq (Pi.single v 1)]
      simp only [Matrix.mul_assoc, unitary_conjTranspose_mul_self_bc, Matrix.mul_one]
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self_bc, Matrix.one_mul]
    calc Uhat.1 * starOp Lx Ly N v 1 * Uhat.1ᴴ
        = (V.1ᴴ * U.1 * V.1) * starOp Lx Ly N v 1 * (Uhat.1ᴴ) := by rw [hUhat_coe]
      _ = (V.1ᴴ * U.1 * V.1) * starOp Lx Ly N v 1 * (V.1ᴴ * U.1ᴴ * V.1) := by
          rw [hUhat_conjTranspose]
      _ = V.1ᴴ * (U.1 * (V.1 * starOp Lx Ly N v 1 * V.1ᴴ) * U.1ᴴ) * V.1 := by
          simp only [Matrix.mul_assoc]
      _ = V.1ᴴ * (U.1 * starFamily Lx Ly N (Pi.single v 1) * U.1ᴴ) * V.1 := by
          rw [hV_star v, starFamily_single]
      _ = V.1ᴴ * plaqFamily Lx Ly N (F *ᵥ Pi.single v 1) * V.1 := by
          rw [hU_star (Pi.single v 1)]
      _ = plaqOp Lx Ly N v (-1) := by
          rw [hV_plaq_inv, plaqFamily_single]
  have hconj_plaq (v : Coord Lx Ly) :
      Uhat.1 * plaqOp Lx Ly N v (-1) * Uhat.1ᴴ = starOp Lx Ly N v 1 := by
    rw [← hconj_star v]
    exact unitary_conj_twice_eq_self Uhat hc _
  have hloc : IsLocalClifford (5 * R + 4) Uhat := by
    have hmul := (hV_loc.inv.mul hU_loc).mul hV_loc
    rwa [show (2 * R + 2) + R + (2 * R + 2) = 5 * R + 4 by omega] at hmul
  exact ⟨Uhat, ⟨hloc, hconj_star, hconj_plaq⟩, (isProportionalToId_def _).mpr ⟨c, hc⟩⟩

/-- General-to-diagonal reduction over `\mathbb{Z}_2` (L981–1020): when the lattice satisfies
`2 * (R + 2) + 1 < Lx ∨ 2 * (R + 2) + 1 < Ly`, any range-`R` `\mathbb{Z}_2` $e$-$m$ exchanging
symmetry `U` with `U^2 ∝ I` reduces via local CSS basis change to a diagonal `\mathbb{Z}_2`
$e$-$m$ exchange `Uhat` of range `5 * R + 14` with `Uhat^2 ∝ I`. -/
theorem reduce_Z2EMSymmetry_to_diagonal {Lx Ly R : ℕ}
    [NeZero Lx] [NeZero Ly]
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ}
    (hU : IsZ2EMSymmetry R U) (hsq : IsProportionalToId (U.1 ^ 2))
    (hL : 2 * (R + 2) + 1 < Lx ∨ 2 * (R + 2) + 1 < Ly) :
    ∃ Uhat : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ,
      IsDiagonalZ2EMExchange (5 * R + 14) Uhat ∧ IsProportionalToId (Uhat.1 ^ 2) := by
  classical
  rw [isZ2EMSymmetry_def] at hU
  rcases hU with ⟨hU_loc, PSet, VSet, hP_dist, hV_dist, hU_star, hU_plaq⟩
  let F : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod 2) :=
    Matrix.of fun q v ↦ if q ∈ PSet v then 1 else 0
  let G : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod 2) :=
    Matrix.of fun w p ↦ if w ∈ VSet p then 1 else 0
  have hF_loc : IsLocalOpMap (R + 2) F := by
    rw [isLocalOpMap_def]
    intro q v hqv
    have hmem : q ∈ PSet v := by
      by_contra h
      exact hqv (by simp [F, h])
    have hd1 : siteDist (Site.plaq q) (Site.vertex v) ≤ R := hP_dist v q hmem
    have hd2 : siteDist (Site.vertex v) (Site.plaq v) = 2 := siteDist_vertex_plaq v
    exact (siteDist_triangle (Site.plaq q) (Site.vertex v) (Site.plaq v)).trans (by omega)
  have hG_loc : IsLocalOpMap (R + 2) G := by
    rw [isLocalOpMap_def]
    intro w p hwp
    have hmem : w ∈ VSet p := by
      by_contra h
      exact hwp (by simp [G, h])
    have hd1 : siteDist (Site.plaq w) (Site.vertex w) = 2 := by
      rw [siteDist_comm]
      exact siteDist_vertex_plaq w
    have hd2 : siteDist (Site.vertex w) (Site.plaq p) ≤ R := hV_dist p w hmem
    exact (siteDist_triangle (Site.plaq w) (Site.vertex w) (Site.plaq p)).trans (by omega)
  have hU_star_single (v : Coord Lx Ly) :
      U.1 * starOp Lx Ly 2 v 1 * U.1ᴴ = plaqFamily Lx Ly 2 (F *ᵥ Pi.single v 1) := by
    rw [hU_star v, finset_prod_plaqOp (Lx := Lx) (Ly := Ly) (N := 2) (PSet v) (fun _ ↦ 1)
      (fun _ _ _ _ _ ↦ commute_plaqOp_plaqOp ..), ← plaqFamily_two_eq_plaqFamilyPos]
    congr 1
    ext q
    simp [F, Matrix.mulVec, dotProduct_single]
  have hU_plaq_single (p : Coord Lx Ly) :
      U.1 * plaqOp Lx Ly 2 p 1 * U.1ᴴ = starFamily Lx Ly 2 (G *ᵥ Pi.single p 1) := by
    rw [hU_plaq p, finset_prod_starOp (Lx := Lx) (Ly := Ly) (N := 2) (VSet p) (fun _ ↦ 1)
      (fun _ _ _ _ _ ↦ commute_starOp_starOp ..)]
    congr 1
    ext w
    simp [G, Matrix.mulVec, dotProduct_single]
  have hU_star_fam (a : Coord Lx Ly → ZMod 2) :
      U.1 * starFamily Lx Ly 2 a * U.1ᴴ = plaqFamily Lx Ly 2 (F *ᵥ a) := by
    suffices h : ∀ s : Finset (Coord Lx Ly),
        U.1 * starFamily Lx Ly 2 (∑ v ∈ s, Pi.single v (a v)) * U.1ᴴ =
          plaqFamily Lx Ly 2 (F *ᵥ ∑ v ∈ s, Pi.single v (a v)) by
      simpa [Finset.univ_sum_single] using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [unitary_mul_conjTranspose_self_bc]
    | insert v s hv ih =>
      have hsingle : U.1 * starFamily Lx Ly 2 (Pi.single v (a v)) * U.1ᴴ =
          plaqFamily Lx Ly 2 (F *ᵥ Pi.single v (a v)) := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a v) with h0 | h1
        · simp [h0, unitary_mul_conjTranspose_self_bc]
        · rw [h1, starFamily_single, hU_star_single]
      rw [Finset.sum_insert hv, ← starFamily_mul, unitary_conj_mul_bc, hsingle, ih,
        plaqFamily_mul, Matrix.mulVec_add]
  have hU_plaq_fam (b : Coord Lx Ly → ZMod 2) :
      U.1 * plaqFamily Lx Ly 2 b * U.1ᴴ = starFamily Lx Ly 2 (G *ᵥ b) := by
    suffices h : ∀ s : Finset (Coord Lx Ly),
        U.1 * plaqFamily Lx Ly 2 (∑ p ∈ s, Pi.single p (b p)) * U.1ᴴ =
          starFamily Lx Ly 2 (G *ᵥ ∑ p ∈ s, Pi.single p (b p)) by
      simpa [Finset.univ_sum_single] using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [unitary_mul_conjTranspose_self_bc]
    | insert p s hp ih =>
      have hsingle : U.1 * plaqFamily Lx Ly 2 (Pi.single p (b p)) * U.1ᴴ =
          starFamily Lx Ly 2 (G *ᵥ Pi.single p (b p)) := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b p) with h0 | h1
        · simp [h0, unitary_mul_conjTranspose_self_bc]
        · rw [h1, plaqFamily_single, show (-1 : ZMod 2) = 1 from rfl, hU_plaq_single]
      rw [Finset.sum_insert hp, ← plaqFamily_mul, unitary_conj_mul_bc, hsingle, ih,
        starFamily_mul, Matrix.mulVec_add]
  obtain ⟨c, hc⟩ := (isProportionalToId_def _).mp hsq
  have hGF : G * F = 1 := by
    have hcol (v : Coord Lx Ly) : (G * F - 1) *ᵥ Pi.single v 1 = 0 := by
      have h1 : starFamily Lx Ly 2 ((G * F) *ᵥ Pi.single v 1) =
          starFamily Lx Ly 2 (Pi.single v 1) := by
        rw [← Matrix.mulVec_mulVec, ← hU_plaq_fam, ← hU_star_fam]
        exact unitary_conj_twice_eq_self U hc _
      rw [starFamily_def, starFamily_def] at h1
      have hinj := (pauliZX_injective_up_to_phase _ _ _ _
        ((one_smul ℂ _).trans (h1.trans (one_smul ℂ _).symm)) one_ne_zero).2.2
      have hker : G1 Lx Ly 2 *ᵥ ((G * F - 1) *ᵥ Pi.single v 1) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hinj
      obtain ⟨w₀, hw₀⟩ := exists_vertex_far_from (2 * (R + 2)) hL (Site.vertex v)
      refine eq_zero_of_G1_mulVec_eq_zero_of_exists_zero Lx Ly 2 hker ⟨w₀, ?_⟩
      by_contra hne
      have hwv : w₀ ≠ v := by
        rintro rfl
        simp at hw₀
      have hGF_ne : (G * F) w₀ v ≠ 0 := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_single, mul_one, hwv] using hne
      have hloc_GF : IsLocalOpMap (2 * (R + 2)) (G * F) := by
        simpa [two_mul] using hG_loc.mul hF_loc
      have hdist : siteDist (Site.vertex w₀) (Site.vertex v) ≤ 2 * (R + 2) := by
        rw [siteDist_vertex_vertex, ← siteDist_plaq_plaq]
        exact (isLocalOpMap_def (2 * (R + 2)) (G * F)).mp hloc_GF w₀ v hGF_ne
      omega
    ext w v
    have h0 := congr_fun (hcol v) w
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_single, mul_one,
      sub_eq_zero] using h0
  have hFG : F * G = 1 := by
    have hcol (p : Coord Lx Ly) : (F * G - 1) *ᵥ Pi.single p 1 = 0 := by
      have h1 : plaqFamily Lx Ly 2 ((F * G) *ᵥ Pi.single p 1) =
          plaqFamily Lx Ly 2 (Pi.single p 1) := by
        rw [← Matrix.mulVec_mulVec, ← hU_star_fam, ← hU_plaq_fam]
        exact unitary_conj_twice_eq_self U hc _
      rw [plaqFamily_def, plaqFamily_def] at h1
      have hinj := neg_inj.mp (pauliZX_injective_up_to_phase _ _ _ _
        ((one_smul ℂ _).trans (h1.trans (one_smul ℂ _).symm)) one_ne_zero).2.1
      have hker : G2 Lx Ly 2 *ᵥ ((F * G - 1) *ᵥ Pi.single p 1) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hinj
      obtain ⟨q₀, hq₀⟩ := exists_plaq_far_from (2 * (R + 2)) hL (Site.plaq p)
      refine eq_zero_of_G2_mulVec_eq_zero_of_exists_zero Lx Ly 2 hker ⟨q₀, ?_⟩
      by_contra hne
      have hqp : q₀ ≠ p := by
        rintro rfl
        simp at hq₀
      have hFG_ne : (F * G) q₀ p ≠ 0 := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_single, mul_one, hqp] using hne
      have hloc_FG : IsLocalOpMap (2 * (R + 2)) (F * G) := by
        simpa [two_mul] using hF_loc.mul hG_loc
      have hdist : siteDist (Site.plaq q₀) (Site.plaq p) ≤ 2 * (R + 2) :=
        (isLocalOpMap_def (2 * (R + 2)) (F * G)).mp hloc_FG q₀ p hFG_ne
      omega
    ext q p
    have h0 := congr_fun (hcol p) q
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_single, mul_one,
      sub_eq_zero] using h0
  have hF_ones : F *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    have h1 : plaqFamily Lx Ly 2 (F *ᵥ (fun _ ↦ 1)) = 1 := by
      rw [← hU_star_fam, starFamily_const, Matrix.mul_one, unitary_mul_conjTranspose_self_bc]
    rw [plaqFamily_def, ← pauliZX_zero_zero] at h1
    have hinj := neg_eq_zero.mp (pauliZX_injective_up_to_phase _ _ _ _
      ((one_smul ℂ _).trans (h1.trans (one_smul ℂ _).symm)) one_ne_zero).2.1
    have hconst := eq_const_of_G2_mulVec_eq_zero Lx Ly 2 hinj
    ext p
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ((F *ᵥ (fun _ ↦ 1)) p) with hp0 | hp1
    · exfalso
      have hzero : F *ᵥ (fun _ ↦ 1) = 0 := funext fun q ↦ (hconst q p).trans hp0
      have hone : (fun _ : Coord Lx Ly ↦ (1 : ZMod 2)) = 0 := by
        calc (fun _ : Coord Lx Ly ↦ (1 : ZMod 2))
            = (1 : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod 2)) *ᵥ (fun _ ↦ 1) := by
              rw [Matrix.one_mulVec]
          _ = (G * F) *ᵥ (fun _ ↦ 1) := by rw [hGF]
          _ = G *ᵥ (F *ᵥ (fun _ ↦ 1)) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hzero, Matrix.mulVec_zero]
      exact one_ne_zero (congr_fun hone (0, 0))
    · exact hp1
  obtain ⟨V, hV_loc, hV_star, hV_plaq⟩ :=
    lemma_2_local_stabilizer_basis_change_Z2 F G hFG hGF hF_loc hG_loc hF_ones
  let Uhat : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ := V⁻¹ * U * V
  have hUhat_sq : IsProportionalToId (Uhat.1 ^ 2) :=
    unitary_conj_isProportionalToId_sq V U ((isProportionalToId_def _).mpr ⟨c, hc⟩)
  obtain ⟨c', hc'⟩ := (isProportionalToId_def _).mp hUhat_sq
  have hUhat_coe : Uhat.1 = V.1ᴴ * U.1 * V.1 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, unitary_inv_coe_bc]
  have hUhat_conjTranspose : Uhat.1ᴴ = V.1ᴴ * U.1ᴴ * V.1 := by
    rw [hUhat_coe, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hconj_star (v : Coord Lx Ly) :
      Uhat.1 * starOp Lx Ly 2 v 1 * Uhat.1ᴴ = plaqOp Lx Ly 2 v 1 := by
    have hV_plaq_inv :
        V.1ᴴ * plaqFamily Lx Ly 2 (F *ᵥ Pi.single v 1) * V.1 =
          plaqFamily Lx Ly 2 (Pi.single v 1) := by
      rw [← hV_plaq (Pi.single v 1)]
      simp only [Matrix.mul_assoc, unitary_conjTranspose_mul_self_bc, Matrix.mul_one]
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self_bc, Matrix.one_mul]
    calc Uhat.1 * starOp Lx Ly 2 v 1 * Uhat.1ᴴ
        = (V.1ᴴ * U.1 * V.1) * starOp Lx Ly 2 v 1 * (Uhat.1ᴴ) := by rw [hUhat_coe]
      _ = (V.1ᴴ * U.1 * V.1) * starOp Lx Ly 2 v 1 * (V.1ᴴ * U.1ᴴ * V.1) := by
          rw [hUhat_conjTranspose]
      _ = V.1ᴴ * (U.1 * (V.1 * starOp Lx Ly 2 v 1 * V.1ᴴ) * U.1ᴴ) * V.1 := by
          simp only [Matrix.mul_assoc]
      _ = V.1ᴴ * (U.1 * starOp Lx Ly 2 v 1 * U.1ᴴ) * V.1 := by
          rw [hV_star v]
      _ = V.1ᴴ * plaqFamily Lx Ly 2 (F *ᵥ Pi.single v 1) * V.1 := by
          rw [hU_star_single v]
      _ = plaqOp Lx Ly 2 v 1 := by
          rw [hV_plaq_inv, plaqFamily_single, show (-1 : ZMod 2) = 1 from rfl]
  have hconj_plaq (v : Coord Lx Ly) :
      Uhat.1 * plaqOp Lx Ly 2 v 1 * Uhat.1ᴴ = starOp Lx Ly 2 v 1 := by
    rw [← hconj_star v]
    exact unitary_conj_twice_eq_self Uhat hc' _
  have hloc : IsLocalClifford (5 * R + 14) Uhat := by
    have hmul := (hV_loc.inv.mul hU_loc).mul hV_loc
    exact hmul.mono (by omega)
  exact ⟨Uhat, ⟨hloc, hconj_star, hconj_plaq⟩, (isProportionalToId_def _).mpr ⟨c', hc'⟩⟩

end GeneralToDiagonalReduction

end Papers.arxiv_2610_02097
