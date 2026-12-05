module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10449.LozengeTiling

/-!
# Placement Probabilities and Dihedral Symmetries of Lozenge Tilings

Defines the horizontal lozenge placement probability `hexHorizProb` and scaled placement
probability `placementProb` $\mathbb{P}(a, b, c, x, y; n)$ on `LozengeTiling a b c`, and proves
the parameter shift, vertical reflection, $180^\circ$ rotation, and $120^\circ$ cyclic
triangle-cover sum identities in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2607_10449.hexHorizProb`, `Papers.arxiv_2607_10449.placementProb`,
  `Papers.arxiv_2607_10449.placementProb_add_shift`
- `Papers.arxiv_2607_10449.hexReflectTriEquiv`,
  `Papers.arxiv_2607_10449.lozengeTilingReflectEquiv`,
  `Papers.arxiv_2607_10449.hexHorizProb_reflect`,
  `Papers.arxiv_2607_10449.placementProb_reflect`
- `Papers.arxiv_2607_10449.hexRot180TriEquiv`,
  `Papers.arxiv_2607_10449.lozengeTilingRot180Equiv`,
  `Papers.arxiv_2607_10449.hexHorizProb_rot180`,
  `Papers.arxiv_2607_10449.placementProb_rot180`
- `Papers.arxiv_2607_10449.hexRot120TriEquiv`,
  `Papers.arxiv_2607_10449.lozengeTilingRot120Equiv`,
  `Papers.arxiv_2607_10449.hexHorizProb_rot120_sum_eq_one`,
  `Papers.arxiv_2607_10449.placementProb_rot120_sum_eq_one`

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Section 1.2 Notation (`main.tex` lines 215--223) and Section 3 shift (lines 314--320):
  `hexHorizProb`, `placementProb`, `placementProb_natCast`, `hexHorizProb_eq_zero_of_bounds`,
  `placementProb_add_shift`.
- `\label{pararedB}` vertical reflection (`main.tex` lines 629--647): `hexReflectTriEquiv`,
  `lozengeTilingReflectEquiv`, `hexHorizProb_reflect`, `placementProb_reflect`,
  `hexRot180TriEquiv`, `lozengeTilingRot180Equiv`, `hexHorizProb_rot180`, `placementProb_rot180`.
- `\label{pararedC}` $120^\circ$ rotation and triangle-cover sum $= 1$ (`main.tex` lines
  661--680): `hexRot120TriEquiv`, `lozengeTilingRot120Equiv`, `hexHorizProb_rot120_sum_eq_one`,
  `placementProb_rot120_sum_eq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_10449

/-! ### Placement probabilities and parameter shift -/

/-- Uniform probability `hexHorizProb a b c x y` that a uniformly chosen lozenge tiling of
$H_{a,b,c}$ contains a horizontal lozenge with south-most vertex at $(x, y) \in \mathbb{Z}^2$. -/
noncomputable def hexHorizProb (a b c : ℕ) (x y : ℤ) : ℚ :=
  (((Finset.univ : Finset (LozengeTiling a b c)).filter fun T ↦ T.HasHorizAt x y).card : ℚ) /
    (Fintype.card (LozengeTiling a b c) : ℚ)

/-- Explicit definition of `hexHorizProb`. -/
theorem hexHorizProb_def (a b c : ℕ) (x y : ℤ) :
    hexHorizProb a b c x y =
      (((Finset.univ : Finset (LozengeTiling a b c)).filter fun T ↦ T.HasHorizAt x y).card : ℚ) /
        (Fintype.card (LozengeTiling a b c) : ℚ) := by rfl

/-- Scaled placement probability $\mathbb{P}(a, b, c, x, y; n)$ of observing a horizontal lozenge
at $(x + 2n, y + 2n)$ in a uniformly random tiling of $H_{a + 2n, b + 2n, c + 2n}$; returns `0`
when any side length $a + 2n$, $b + 2n$, or $c + 2n$ is negative. -/
noncomputable def placementProb (a b c x y : ℤ) (n : ℕ) : ℚ :=
  if 0 ≤ a + 2 * (n : ℤ) ∧ 0 ≤ b + 2 * (n : ℤ) ∧ 0 ≤ c + 2 * (n : ℤ) then
    hexHorizProb (a + 2 * (n : ℤ)).toNat (b + 2 * (n : ℤ)).toNat (c + 2 * (n : ℤ)).toNat
      (x + 2 * (n : ℤ)) (y + 2 * (n : ℤ)) else 0

/-- Explicit definition of `placementProb`. -/
theorem placementProb_def (a b c x y : ℤ) (n : ℕ) :
    placementProb a b c x y n =
      if 0 ≤ a + 2 * (n : ℤ) ∧ 0 ≤ b + 2 * (n : ℤ) ∧ 0 ≤ c + 2 * (n : ℤ) then
        hexHorizProb (a + 2 * (n : ℤ)).toNat (b + 2 * (n : ℤ)).toNat (c + 2 * (n : ℤ)).toNat
          (x + 2 * (n : ℤ)) (y + 2 * (n : ℤ)) else 0 := by rfl

/-- Evaluation of `placementProb` on natural-number side-length offsets. -/
@[simp, grind =]
theorem placementProb_natCast (a b c : ℕ) (x y : ℤ) (n : ℕ) :
    placementProb a b c x y n =
      hexHorizProb (a + 2 * n) (b + 2 * n) (c + 2 * n) (x + 2 * n) (y + 2 * n) := by
  rw [placementProb, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by positivity, by positivity,
    by positivity⟩ h]
  have toNat_eq (m : ℕ) : ((m : ℤ) + 2 * (n : ℤ)).toNat = m + 2 * n := by
    rw [show (m : ℤ) + 2 * (n : ℤ) = ((m + 2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  rw [toNat_eq, toNat_eq, toNat_eq]

/-- Out-of-bounds vanishing of `hexHorizProb`. -/
theorem hexHorizProb_eq_zero_of_bounds {a b c : ℕ} {x y : ℤ}
    (hb : x < 1 ∨ (a : ℤ) + b ≤ x ∨ y < 0 ∨ (a : ℤ) + c ≤ y ∨
      x - y < 1 - (c : ℤ) ∨ (b : ℤ) < x - y) : hexHorizProb a b c x y = 0 := by
  rw [hexHorizProb, Finset.filter_eq_empty_iff.mpr fun T _ ↦ T.not_hasHorizAt_of_bounds hb,
    Finset.card_empty, Nat.cast_zero, zero_div]

/-- Shift identity $\mathbb{P}(a, b, c, x, y; n + n_0) =
\mathbb{P}(a + 2n_0, b + 2n_0, c + 2n_0, x + 2n_0, y + 2n_0; n)$ reducing arbitrary integer
parameters to non-negative parameters for $n \ge n_0$. -/
theorem placementProb_add_shift (a b c x y : ℤ) (n n₀ : ℕ) :
    placementProb a b c x y (n + n₀) =
      placementProb (a + 2 * n₀) (b + 2 * n₀) (c + 2 * n₀) (x + 2 * n₀) (y + 2 * n₀) n := by
  dsimp only [placementProb]
  have hshift (z : ℤ) : z + 2 * ((n + n₀ : ℕ) : ℤ) = z + 2 * (n₀ : ℤ) + 2 * (n : ℤ) := by
    push_cast; ring
  rw [hshift a, hshift b, hshift c, hshift x, hshift y]

/-! ### Dihedral symmetries of lozenge tilings and placement probabilities -/

private def mapTilingFwd {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (f : HexTriangle a₁ b₁ c₁ ≃ HexTriangle a₂ b₂ c₂)
    (hf : ∀ u v, (hexDualGraph a₁ b₁ c₁).Adj u v ↔ (hexDualGraph a₂ b₂ c₂).Adj (f u) (f v))
    (T : LozengeTiling a₁ b₁ c₁) : LozengeTiling a₂ b₂ c₂ :=
  ⟨{ verts := Set.univ, Adj := fun u v ↦ T.matching.Adj (f.symm u) (f.symm v)
     adj_sub := fun h ↦ by
       have h1 := (hf _ _).mp (T.matching.adj_sub h)
       rwa [f.apply_symm_apply, f.apply_symm_apply] at h1
     edge_vert := fun _ ↦ Set.mem_univ _, symm := ⟨fun _ _ h ↦ T.matching.adj_symm h⟩ },
   SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun u ↦ by
     obtain ⟨w, hw, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp T.isPerfectMatching
       (f.symm u)
     exact ⟨f w, by dsimp; rwa [f.symm_apply_apply],
       fun v hv ↦ by simpa using congrArg f (huniq (f.symm v) hv)⟩⟩

private def mapTiling {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (e : HexTriangle a₁ b₁ c₁ ≃ HexTriangle a₂ b₂ c₂)
    (hadj : ∀ u v, (hexDualGraph a₁ b₁ c₁).Adj u v ↔ (hexDualGraph a₂ b₂ c₂).Adj (e u) (e v)) :
    LozengeTiling a₁ b₁ c₁ ≃ LozengeTiling a₂ b₂ c₂ where
  toFun := mapTilingFwd e hadj
  invFun := mapTilingFwd e.symm fun u v ↦ by
    have h := (hadj (e.symm u) (e.symm v)).symm
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h
  left_inv T := by
    ext u v <;> [exact ⟨fun _ ↦ T.isPerfectMatching.2 u, fun _ ↦ Set.mem_univ u⟩;
      exact ⟨fun h ↦ by simpa [mapTilingFwd] using h, fun h ↦ by simpa [mapTilingFwd] using h⟩]
  right_inv T := by
    ext u v <;> [exact ⟨fun _ ↦ T.isPerfectMatching.2 u, fun _ ↦ Set.mem_univ u⟩;
      exact ⟨fun h ↦ by simpa [mapTilingFwd] using h, fun h ↦ by simpa [mapTilingFwd] using h⟩]

private lemma mapTiling_adj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (e : HexTriangle a₁ b₁ c₁ ≃ HexTriangle a₂ b₂ c₂)
    (hadj : ∀ u v, (hexDualGraph a₁ b₁ c₁).Adj u v ↔ (hexDualGraph a₂ b₂ c₂).Adj (e u) (e v))
    (T : LozengeTiling a₁ b₁ c₁) (u v : HexTriangle a₂ b₂ c₂) :
    (mapTiling e hadj T).matching.Adj u v ↔ T.matching.Adj (e.symm u) (e.symm v) := Iff.rfl

private lemma card_filter_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x ↔ Q (e x)) :
    ((Finset.univ : Finset α).filter P).card = ((Finset.univ : Finset β).filter Q).card :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hPQ (e.symm y)).mpr (by simpa using (Finset.mem_filter.mp hy).2)⟩, e.apply_symm_apply y⟩)

/-- Vertical reflection bijection between unit triangles of $H_{a,b,c}$ and $H_{b,a,c}$, sending
$(r, x, y)$ to $(!r, a + b - x, b + y - x)$. -/
def hexReflectTriEquiv (a b c : ℕ) : HexTriangle a b c ≃ HexTriangle b a c where
  toFun u := ⟨!u.isRight, (a : ℤ) + b - u.x, (b : ℤ) + u.y - u.x, by
    have hb := u.bounds
    cases hR : u.isRight <;> simp only [hR, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega⟩
  invFun v := ⟨!v.isRight, (b : ℤ) + a - v.x, (a : ℤ) + v.y - v.x, by
    have hb := v.bounds
    cases hR : v.isRight <;> simp only [hR, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega⟩
  left_inv u := HexTriangle.ext (Bool.not_not _) (by dsimp; omega) (by dsimp; omega)
  right_inv v := HexTriangle.ext (Bool.not_not _) (by dsimp; omega) (by dsimp; omega)

/-- Vertical reflection bijection between lozenge tilings of $H_{a,b,c}$ and $H_{b,a,c}$. -/
def lozengeTilingReflectEquiv (a b c : ℕ) : LozengeTiling a b c ≃ LozengeTiling b a c :=
  mapTiling (hexReflectTriEquiv a b c) fun u v ↦ by
    rcases u with ⟨ru, xu, yu, _⟩; rcases v with ⟨rv, xv, yv, _⟩
    rw [hexDualGraph_adj_iff, hexDualGraph_adj_iff]
    cases ru <;> cases rv <;> dsimp [hexReflectTriEquiv]
    · simp
    · refine ⟨?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · cases h
        · exact Or.inl ⟨rfl, rfl, by omega⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · exact Or.inr ⟨rfl, rfl, by omega⟩
        · simp at h
    · refine ⟨?_, ?_⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · exact Or.inr ⟨rfl, rfl, by omega⟩
        · cases h
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · simp at h
        · exact Or.inl ⟨rfl, rfl, by omega⟩
    · simp

/-- Vertical reflection maps horizontal lozenges at $(x, y)$ in $H_{a,b,c}$ to horizontal lozenges
at $(a + b - x, b + y - x)$ in $H_{b,a,c}$. -/
theorem hasHorizAt_lozengeTilingReflectEquiv {a b c : ℕ} (T : LozengeTiling a b c) (x y : ℤ) :
    (lozengeTilingReflectEquiv a b c T).HasHorizAt ((a : ℤ) + b - x) ((b : ℤ) + y - x) ↔
      T.HasHorizAt x y := by
  simp only [LozengeTiling.hasHorizAt_iff]
  refine ⟨fun ⟨hL', hR', hadj'⟩ ↦ ⟨by omega, by omega, ?_⟩,
    fun ⟨hL, hR, hadj⟩ ↦ ⟨by omega, by omega, ?_⟩⟩
  · rw [lozengeTilingReflectEquiv, mapTiling_adj] at hadj'
    have he1 : (hexReflectTriEquiv a b c).symm ⟨false, (a : ℤ) + b - x, (b : ℤ) + y - x,
        by simpa using hL'⟩ = ⟨true, x, y, by simp only [↓reduceIte]; omega⟩ :=
      HexTriangle.ext rfl (by dsimp [hexReflectTriEquiv]; ring)
        (by dsimp [hexReflectTriEquiv]; ring)
    have he2 : (hexReflectTriEquiv a b c).symm ⟨true, (a : ℤ) + b - x, (b : ℤ) + y - x,
        by simpa using hR'⟩ =
        ⟨false, x, y, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ :=
      HexTriangle.ext rfl (by dsimp [hexReflectTriEquiv]; ring)
        (by dsimp [hexReflectTriEquiv]; ring)
    rw [he1, he2] at hadj'; exact T.matching.adj_symm hadj'
  · rw [lozengeTilingReflectEquiv, mapTiling_adj]
    have he1 : (hexReflectTriEquiv a b c).symm ⟨false, (a : ℤ) + b - x, (b : ℤ) + y - x,
        by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ = ⟨true, x, y, by simpa using hR⟩ :=
      HexTriangle.ext rfl (by dsimp [hexReflectTriEquiv]; ring)
        (by dsimp [hexReflectTriEquiv]; ring)
    have he2 : (hexReflectTriEquiv a b c).symm ⟨true, (a : ℤ) + b - x, (b : ℤ) + y - x,
        by simp only [↓reduceIte]; omega⟩ = ⟨false, x, y, by simpa using hL⟩ :=
      HexTriangle.ext rfl (by dsimp [hexReflectTriEquiv]; ring)
        (by dsimp [hexReflectTriEquiv]; ring)
    rw [he1, he2]; exact T.matching.adj_symm hadj

/-- Vertical reflection identity for horizontal placement probabilities:
$\mathrm{hexHorizProb}(a, b, c, x, y) = \mathrm{hexHorizProb}(b, a, c, a + b - x, b + y - x)$. -/
theorem hexHorizProb_reflect (a b c : ℕ) (x y : ℤ) :
    hexHorizProb a b c x y = hexHorizProb b a c ((a : ℤ) + b - x) ((b : ℤ) + y - x) := by
  rw [hexHorizProb, hexHorizProb, card_filter_congr (lozengeTilingReflectEquiv a b c)
    (fun T ↦ T.HasHorizAt x y)
    (fun T' ↦ T'.HasHorizAt ((a : ℤ) + b - x) ((b : ℤ) + y - x))
    (fun T ↦ (hasHorizAt_lozengeTilingReflectEquiv T x y).symm),
    Fintype.card_congr (lozengeTilingReflectEquiv a b c)]

/-- Scaled vertical reflection identity:
$\mathbb{P}(a, b, c, x, y; n) = \mathbb{P}(b, a, c, a + b - x, b + y - x; n)$. -/
theorem placementProb_reflect (a b c x y : ℤ) (n : ℕ) :
    placementProb a b c x y n = placementProb b a c (a + b - x) (b + y - x) n := by
  dsimp only [placementProb]; split_ifs <;> [skip; omega; omega; rfl]
  rw [hexHorizProb_reflect]; congr 1 <;> omega

/-- $180^\circ$ rotation involution on unit triangles of $H_{a,b,c}$, sending $(r, x, y)$ to
$(!r, a + b - x, a + c - 1 - y)$. -/
def hexRot180TriEquiv (a b c : ℕ) : HexTriangle a b c ≃ HexTriangle a b c where
  toFun u := ⟨!u.isRight, (a : ℤ) + b - u.x, (a : ℤ) + c - 1 - u.y, by
    have hb := u.bounds; cases hR : u.isRight <;> simp only [hR, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega⟩
  invFun v := ⟨!v.isRight, (a : ℤ) + b - v.x, (a : ℤ) + c - 1 - v.y, by
    have hb := v.bounds; cases hR : v.isRight <;> simp only [hR, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega⟩
  left_inv u := HexTriangle.ext (Bool.not_not _) (by dsimp; omega) (by dsimp; omega)
  right_inv v := HexTriangle.ext (Bool.not_not _) (by dsimp; omega) (by dsimp; omega)

/-- $180^\circ$ rotation bijection on lozenge tilings of $H_{a,b,c}$. -/
def lozengeTilingRot180Equiv (a b c : ℕ) : LozengeTiling a b c ≃ LozengeTiling a b c :=
  mapTiling (hexRot180TriEquiv a b c) fun u v ↦ by
    rcases u with ⟨ru, xu, yu, _⟩; rcases v with ⟨rv, xv, yv, _⟩
    rw [hexDualGraph_adj_iff, hexDualGraph_adj_iff]
    cases ru <;> cases rv <;> dsimp [hexRot180TriEquiv]
    · simp
    · refine ⟨?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · cases h
        · exact Or.inl ⟨rfl, rfl, by omega⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · exact Or.inr ⟨rfl, rfl, by omega⟩
        · simp at h
    · refine ⟨?_, ?_⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · exact Or.inr ⟨rfl, rfl, by omega⟩
        · cases h
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · simp at h
        · exact Or.inl ⟨rfl, rfl, by omega⟩
    · simp

/-- $180^\circ$ rotation identity for horizontal placement probabilities:
$\mathrm{hexHorizProb}(a, b, c, x, y) = \mathrm{hexHorizProb}(a, b, c, a + b - x, a + c - 1 - y)$.
-/
theorem hexHorizProb_rot180 (a b c : ℕ) (x y : ℤ) :
    hexHorizProb a b c x y = hexHorizProb a b c ((a : ℤ) + b - x) ((a : ℤ) + c - 1 - y) := by
  have hc : ((Finset.univ : Finset (LozengeTiling a b c)).filter fun T ↦ T.HasHorizAt x y).card =
      ((Finset.univ : Finset (LozengeTiling a b c)).filter
        fun T' ↦ T'.HasHorizAt ((a : ℤ) + b - x) ((a : ℤ) + c - 1 - y)).card := by
    refine card_filter_congr (lozengeTilingRot180Equiv a b c) (fun T ↦ T.HasHorizAt x y)
      (fun T' ↦ T'.HasHorizAt ((a : ℤ) + b - x) ((a : ℤ) + c - 1 - y)) fun T ↦ ?_
    simp only [LozengeTiling.hasHorizAt_iff]
    refine ⟨fun ⟨hL, hR, hadj⟩ ↦ ⟨by omega, by omega, ?_⟩,
      fun ⟨hL', hR', hadj'⟩ ↦ ⟨by omega, by omega, ?_⟩⟩
    · rw [lozengeTilingRot180Equiv, mapTiling_adj]
      have he1 : (hexRot180TriEquiv a b c).symm ⟨false, (a : ℤ) + b - x, (a : ℤ) + c - 1 - y,
          by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ =
          ⟨true, x, y, by simpa using hR⟩ :=
        HexTriangle.ext rfl (by dsimp [hexRot180TriEquiv]; ring)
          (by dsimp [hexRot180TriEquiv]; ring)
      have he2 : (hexRot180TriEquiv a b c).symm ⟨true, (a : ℤ) + b - x, (a : ℤ) + c - 1 - y,
          by simp only [↓reduceIte]; omega⟩ = ⟨false, x, y, by simpa using hL⟩ :=
        HexTriangle.ext rfl (by dsimp [hexRot180TriEquiv]; ring)
          (by dsimp [hexRot180TriEquiv]; ring)
      rw [he1, he2]; exact T.matching.adj_symm hadj
    · rw [lozengeTilingRot180Equiv, mapTiling_adj] at hadj'
      have he1 : (hexRot180TriEquiv a b c).symm ⟨false, (a : ℤ) + b - x, (a : ℤ) + c - 1 - y,
          by simpa using hL'⟩ = ⟨true, x, y, by simp only [↓reduceIte]; omega⟩ :=
        HexTriangle.ext rfl (by dsimp [hexRot180TriEquiv]; ring)
          (by dsimp [hexRot180TriEquiv]; ring)
      have he2 : (hexRot180TriEquiv a b c).symm ⟨true, (a : ℤ) + b - x, (a : ℤ) + c - 1 - y,
          by simpa using hR'⟩ =
          ⟨false, x, y, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ :=
        HexTriangle.ext rfl (by dsimp [hexRot180TriEquiv]; ring)
          (by dsimp [hexRot180TriEquiv]; ring)
      rw [he1, he2] at hadj'; exact T.matching.adj_symm hadj'
  rw [hexHorizProb, hexHorizProb, hc]

/-- Scaled $180^\circ$ rotation identity:
$\mathbb{P}(a, b, c, x, y; n) = \mathbb{P}(a, b, c, a + b - x, a + c - 1 - y; n)$. -/
theorem placementProb_rot180 (a b c x y : ℤ) (n : ℕ) :
    placementProb a b c x y n = placementProb a b c (a + b - x) (a + c - 1 - y) n := by
  dsimp only [placementProb]; split_ifs <;> [skip; rfl]
  rw [hexHorizProb_rot180]; congr 1 <;> omega

/-- $120^\circ$ cyclic rotation bijection between unit triangles of $H_{a,b,c}$ and $H_{b,c,a}$,
sending $T_R(x, y)$ to $T_R(b - x + y, a + b - 1 - x)$ and $T_L(x', y')$ to
$T_L(b + 1 - x' + y', a + b - x')$. -/
def hexRot120TriEquiv (a b c : ℕ) : HexTriangle a b c ≃ HexTriangle b c a where
  toFun u := ⟨u.isRight,
    if u.isRight then (b : ℤ) - u.x + u.y else (b : ℤ) + 1 - u.x + u.y,
    if u.isRight then (a : ℤ) + b - 1 - u.x else (a : ℤ) + b - u.x, by
    have hb := u.bounds
    cases hR : u.isRight <;> simp only [hR, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega⟩
  invFun v := ⟨v.isRight,
    if v.isRight then (a : ℤ) + b - 1 - v.y else (a : ℤ) + b - v.y,
    (a : ℤ) - 1 + v.x - v.y, by
    have hb := v.bounds
    cases hR : v.isRight <;> simp only [hR, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega⟩
  left_inv u := by rcases u with ⟨r, x, y, _⟩; cases r <;> (ext <;> dsimp <;> omega)
  right_inv v := by rcases v with ⟨r, x, y, _⟩; cases r <;> (ext <;> dsimp <;> omega)

/-- $120^\circ$ cyclic rotation bijection between lozenge tilings of $H_{a,b,c}$ and $H_{b,c,a}$.
-/
def lozengeTilingRot120Equiv (a b c : ℕ) : LozengeTiling a b c ≃ LozengeTiling b c a :=
  mapTiling (hexRot120TriEquiv a b c) fun u v ↦ by
    rcases u with ⟨ru, xu, yu, _⟩; rcases v with ⟨rv, xv, yv, _⟩
    rw [hexDualGraph_adj_iff, hexDualGraph_adj_iff]
    cases ru <;> cases rv <;> dsimp [hexRot120TriEquiv]
    · simp
    · refine ⟨?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · cases h
        · exact Or.inr ⟨rfl, rfl, by omega⟩
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · cases h
        · exact Or.inr ⟨rfl, rfl, by omega⟩
    · refine ⟨?_, ?_⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · exact Or.inl ⟨rfl, rfl, by omega⟩
        · cases h
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · exact Or.inl ⟨rfl, rfl, by omega⟩
        · cases h
    · simp

private lemma card_partition3 {α : Type*} [Fintype α] {P0 P1 P2 : α → Prop}
    [DecidablePred P0] [DecidablePred P1] [DecidablePred P2]
    (hpart : ∀ x : α,
      (P0 x ∧ ¬ P1 x ∧ ¬ P2 x) ∨ (¬ P0 x ∧ P1 x ∧ ¬ P2 x) ∨ (¬ P0 x ∧ ¬ P1 x ∧ P2 x)) :
    ((Finset.univ : Finset α).filter P0).card + ((Finset.univ : Finset α).filter P1).card +
      ((Finset.univ : Finset α).filter P2).card = Fintype.card α := by
  classical
  set U : Finset α := Finset.univ
  have hd01 : Disjoint (U.filter P0) (U.filter P1) := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
    have hp0 := (Finset.mem_filter.mp h0).2; have hp1 := (Finset.mem_filter.mp h1).2
    rcases hpart x with ⟨_, hn1, _⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩ <;> contradiction
  have hd012 : Disjoint (U.filter P0 ∪ U.filter P1) (U.filter P2) :=
    Finset.disjoint_left.mpr fun x h01 h2 ↦ by
      have hp2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have hp0 := (Finset.mem_filter.mp h0).2
        rcases hpart x with ⟨_, _, hn2⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩ <;> contradiction
      · have hp1 := (Finset.mem_filter.mp h1).2
        rcases hpart x with ⟨_, hn1, _⟩ | ⟨_, _, hn2⟩ | ⟨_, hn1, _⟩ <;> contradiction
  have hunion : U.filter P0 ∪ U.filter P1 ∪ U.filter P2 = U := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, U, Finset.mem_univ, true_and, iff_true]
    rcases hpart x with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    exacts [Or.inl (Or.inl h0), Or.inl (Or.inr h1), Or.inr h2]
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012,
    hunion, Finset.card_univ]

/-- **Three-orientation cover identity**: for every right-pointing unit triangle $T_R(x, y)$ inside
$H_{a,b,c}$, the probabilities of covering $T_R(x, y)$ by the three lozenge orientations sum to
$1$, expressed via $120^\circ$ cyclic rotations as horizontal placement probabilities in
$H_{a,b,c}$, $H_{b,c,a}$, and $H_{c,a,b}$:
$$\mathrm{hexHorizProb}(a, b, c, x, y) + \mathrm{hexHorizProb}(b, c, a, b - x + y, a + b - 1 - x) +
  \mathrm{hexHorizProb}(c, a, b, a + c - 1 - y, c + x - 1 - y) = 1.$$ -/
theorem hexHorizProb_rot120_sum_eq_one {a b c : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ (a : ℤ) + b - 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (a : ℤ) + c - 1)
    (hd1 : 1 - (c : ℤ) ≤ x - y) (hd2 : x - y ≤ b) :
    hexHorizProb a b c x y +
      hexHorizProb b c a ((b : ℤ) - x + y) ((a : ℤ) + b - 1 - x) +
      hexHorizProb c a b ((a : ℤ) + c - 1 - y) ((c : ℤ) + x - 1 - y) = 1 := by
  let e1 := lozengeTilingRot120Equiv a b c
  let e2 := (lozengeTilingRot120Equiv a b c).trans (lozengeTilingRot120Equiv b c a)
  let P0 : LozengeTiling a b c → Prop := fun T ↦ T.HasHorizAt x y
  let P1 : LozengeTiling a b c → Prop :=
    fun T ↦ (e1 T).HasHorizAt ((b : ℤ) - x + y) ((a : ℤ) + b - 1 - x)
  let P2 : LozengeTiling a b c → Prop :=
    fun T ↦ (e2 T).HasHorizAt ((a : ℤ) + c - 1 - y) ((c : ℤ) + x - 1 - y)
  have hc1 := card_filter_congr e1 P1
    (fun T' ↦ T'.HasHorizAt ((b : ℤ) - x + y) ((a : ℤ) + b - 1 - x)) fun _ ↦ Iff.rfl
  have hc2 := card_filter_congr e2 P2
    (fun T'' ↦ T''.HasHorizAt ((a : ℤ) + c - 1 - y) ((c : ℤ) + x - 1 - y)) fun _ ↦ Iff.rfl
  let u0 : HexTriangle a b c := ⟨true, x, y, by simp only [↓reduceIte]; omega⟩
  have hsum_nat := card_partition3 (P0 := P0) (P1 := P1) (P2 := P2) fun T ↦ by
    obtain ⟨v, hv, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp T.isPerfectMatching u0
    have hvR : v.isRight = false ∧
        ((v.x = x ∧ v.y = y) ∨ (v.x = x + 1 ∧ v.y = y) ∨ (v.x = x + 1 ∧ v.y = y + 1)) := by
      rcases (hexDualGraph_adj_iff u0 v).mp (T.matching.adj_sub hv) with
        ⟨_, h1, h2⟩ | ⟨_, hu, _⟩ <;> [exact ⟨h1, h2⟩; cases hu]
    have hvb := v.bounds; simp only [hvR.1, Bool.false_eq_true, ↓reduceIte] at hvb
    have hP0_iff : P0 T ↔ v.x = x ∧ v.y = y := by
      simp only [P0, LozengeTiling.hasHorizAt_def]
      refine ⟨fun ⟨hL, hR, hadj⟩ ↦ ?_, fun ⟨hvx, hvy⟩ ↦ ?_⟩
      · have hv_eq := huniq ⟨false, x, y, hL⟩
          ((HexTriangle.ext rfl rfl rfl : (⟨true, x, y, hR⟩ : HexTriangle a b c) = u0) ▸
            T.matching.adj_symm hadj)
        exact ⟨(congrArg HexTriangle.x hv_eq).symm, (congrArg HexTriangle.y hv_eq).symm⟩
      · have hL : (if false then 0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 else 1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
            0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b := by
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        have hv_eq : v = ⟨false, x, y, hL⟩ := HexTriangle.ext hvR.1 hvx hvy
        exact ⟨hL, u0.bounds, T.matching.adj_symm (hv_eq ▸ hv)⟩
    have hP1_iff : P1 T ↔ v.x = x + 1 ∧ v.y = y := by
      simp only [P1, e1, LozengeTiling.hasHorizAt_iff]
      refine ⟨fun ⟨hL, hR, hadj⟩ ↦ ?_, fun ⟨hvx, hvy⟩ ↦ ⟨by omega, by omega, ?_⟩⟩
      · rw [lozengeTilingRot120Equiv, mapTiling_adj] at hadj
        have hv_eq := huniq _ ((HexTriangle.ext rfl (by dsimp [hexRot120TriEquiv, u0]; ring)
            (by dsimp [hexRot120TriEquiv, u0]; ring) : (hexRot120TriEquiv a b c).symm
              ⟨true, (b : ℤ) - x + y, (a : ℤ) + b - 1 - x, by simpa using hR⟩ = u0) ▸
            T.matching.adj_symm hadj)
        exact ⟨(congrArg HexTriangle.x hv_eq).symm.trans (by dsimp [hexRot120TriEquiv]; ring),
          (congrArg HexTriangle.y hv_eq).symm.trans (by dsimp [hexRot120TriEquiv]; ring)⟩
      · rw [lozengeTilingRot120Equiv, mapTiling_adj]
        have heL : (hexRot120TriEquiv a b c).symm ⟨false, (b : ℤ) - x + y, (a : ℤ) + b - 1 - x,
            by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ = v :=
          HexTriangle.ext hvR.1.symm (by dsimp [hexRot120TriEquiv]; omega)
            (by dsimp [hexRot120TriEquiv]; omega)
        have heR : (hexRot120TriEquiv a b c).symm ⟨true, (b : ℤ) - x + y, (a : ℤ) + b - 1 - x,
            by simp only [↓reduceIte]; omega⟩ = u0 :=
          HexTriangle.ext rfl (by dsimp [hexRot120TriEquiv, u0]; ring)
            (by dsimp [hexRot120TriEquiv, u0]; ring)
        rw [heL, heR]; exact T.matching.adj_symm hv
    have hP2_iff : P2 T ↔ v.x = x + 1 ∧ v.y = y + 1 := by
      simp only [P2, e2, Equiv.trans_apply, LozengeTiling.hasHorizAt_iff]
      refine ⟨fun ⟨hL, hR, hadj⟩ ↦ ?_, fun ⟨hvx, hvy⟩ ↦ ⟨by omega, by omega, ?_⟩⟩
      · rw [lozengeTilingRot120Equiv, mapTiling_adj, lozengeTilingRot120Equiv, mapTiling_adj]
          at hadj
        have hv_eq := huniq _ ((HexTriangle.ext rfl (by dsimp [hexRot120TriEquiv, u0]; ring)
            (by dsimp [hexRot120TriEquiv, u0]; ring) :
              (hexRot120TriEquiv a b c).symm ((hexRot120TriEquiv b c a).symm
                ⟨true, (a : ℤ) + c - 1 - y, (c : ℤ) + x - 1 - y, by simpa using hR⟩) = u0) ▸
            T.matching.adj_symm hadj)
        exact ⟨(congrArg HexTriangle.x hv_eq).symm.trans (by dsimp [hexRot120TriEquiv]; ring),
          (congrArg HexTriangle.y hv_eq).symm.trans (by dsimp [hexRot120TriEquiv]; ring)⟩
      · rw [lozengeTilingRot120Equiv, mapTiling_adj, lozengeTilingRot120Equiv, mapTiling_adj]
        have heL : (hexRot120TriEquiv a b c).symm ((hexRot120TriEquiv b c a).symm
            ⟨false, (a : ℤ) + c - 1 - y, (c : ℤ) + x - 1 - y,
              by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩) = v :=
          HexTriangle.ext hvR.1.symm (by dsimp [hexRot120TriEquiv]; omega)
            (by dsimp [hexRot120TriEquiv]; omega)
        have heR : (hexRot120TriEquiv a b c).symm ((hexRot120TriEquiv b c a).symm
            ⟨true, (a : ℤ) + c - 1 - y, (c : ℤ) + x - 1 - y,
              by simp only [↓reduceIte]; omega⟩) = u0 :=
          HexTriangle.ext rfl (by dsimp [hexRot120TriEquiv, u0]; ring)
            (by dsimp [hexRot120TriEquiv, u0]; ring)
        rw [heL, heR]; exact T.matching.adj_symm hv
    rw [hP0_iff, hP1_iff, hP2_iff]
    rcases hvR.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [left; (right; left); (right; right)] <;>
      omega
  rw [hexHorizProb, hexHorizProb, hexHorizProb, ← Fintype.card_congr e1, ← Fintype.card_congr e2,
    ← hc1, ← hc2, ← add_div, ← add_div, show
      (((Finset.univ : Finset (LozengeTiling a b c)).filter P0).card : ℚ) +
      (((Finset.univ : Finset (LozengeTiling a b c)).filter P1).card : ℚ) +
      (((Finset.univ : Finset (LozengeTiling a b c)).filter P2).card : ℚ) =
      (Fintype.card (LozengeTiling a b c) : ℚ) by exact_mod_cast hsum_nat,
    div_self (by exact_mod_cast (card_lozengeTiling_pos a b c).ne')]

/-- Scaled $120^\circ$ cyclic rotation sum-to-$1$ identity for $H_{0,0,c}$ at scale $n$ (used in
the reduction of parameter $c$):
$$\mathbb{P}(0, 0, c, x, y; n) + \mathbb{P}(0, c, 0, y - x, -x - 1; n) +
  \mathbb{P}(c, 0, 0, c - 1 - y, c + x - 1 - y; n) = 1$$
whenever the triangle $T_R(x + 2n, y + 2n)$ lies inside $H_{2n, 2n, c + 2n}$. -/
theorem placementProb_rot120_sum_eq_one {c x y : ℤ} {n : ℕ}
    (hc0 : 0 ≤ c + 2 * (n : ℤ))
    (hx0 : 0 ≤ x + 2 * (n : ℤ)) (hx1 : x + 2 * (n : ℤ) ≤ 4 * (n : ℤ) - 1)
    (hy0 : 0 ≤ y + 2 * (n : ℤ)) (hy1 : y + 2 * (n : ℤ) ≤ c + 4 * (n : ℤ) - 1)
    (hd1 : 1 - (c + 2 * (n : ℤ)) ≤ x - y) (hd2 : x - y ≤ 2 * (n : ℤ)) :
    placementProb 0 0 c x y n +
      placementProb 0 c 0 (y - x) (-x - 1) n +
      placementProb c 0 0 (c - 1 - y) (c + x - 1 - y) n = 1 := by
  have hn0 : 0 ≤ (0 : ℤ) + 2 * (n : ℤ) := by positivity
  rw [placementProb, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn0, hn0, hc0⟩ h,
    placementProb, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn0, hc0, hn0⟩ h,
    placementProb, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc0, hn0, hn0⟩ h]
  have hz : ((0 : ℤ) + 2 * (n : ℤ)).toNat = 2 * n := by
    rw [zero_add, show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hcz : (((c + 2 * (n : ℤ)).toNat : ℕ) : ℤ) = c + 2 * (n : ℤ) := Int.toNat_of_nonneg hc0
  rw [hz]
  have hmain := hexHorizProb_rot120_sum_eq_one (a := 2 * n) (b := 2 * n)
    (c := (c + 2 * (n : ℤ)).toNat) (x := x + 2 * (n : ℤ)) (y := y + 2 * (n : ℤ))
    hx0 (by push_cast; omega) hy0 (by push_cast; omega) (by omega) (by push_cast; omega)
  rwa [show ((2 * n : ℕ) : ℤ) - (x + 2 * (n : ℤ)) + (y + 2 * (n : ℤ)) =
        y - x + 2 * (n : ℤ) by push_cast; ring,
      show ((2 * n : ℕ) : ℤ) + (2 * n : ℕ) - 1 - (x + 2 * (n : ℤ)) =
        -x - 1 + 2 * (n : ℤ) by push_cast; ring,
      show ((2 * n : ℕ) : ℤ) + ((c + 2 * (n : ℤ)).toNat : ℤ) - 1 - (y + 2 * (n : ℤ)) =
        c - 1 - y + 2 * (n : ℤ) by push_cast; rw [hcz]; ring,
      show (((c + 2 * (n : ℤ)).toNat : ℕ) : ℤ) + (x + 2 * (n : ℤ)) - 1 - (y + 2 * (n : ℤ)) =
        c + x - 1 - y + 2 * (n : ℤ) by rw [hcz]; ring] at hmain

end Papers.arxiv_2607_10449
