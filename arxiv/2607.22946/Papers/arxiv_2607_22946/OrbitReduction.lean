module

public import Papers.arxiv_2607_22946.ActionTables

/-!
# Orbit-Fiber Reductions and Two-Generator Classification Equivalences

Provides computable bijections for rows and permutations on `Fin 1`, `Fin 2`, and `Fin 3`,
canonical `S_3`-orbit decompositions for idempotent (`7` orbits, `23` maps) and involutive
(`2` orbits, `4` maps) partial transformations on `Fin 3`, orbit-fiber equivalences
(`idem3FiberEquiv`, `idem3FiberEquivSnd`, `invol3FiberEquiv`), and quotient classification
equivalences (`fiberClassifyEquiv`, `pairActionEquiv`, `pairQuotientEquiv`, `pairClassifyEquiv`,
`pairSmallClassifyEquiv`) for two-generator finite monoids.

## Main declarations

- **Finite row & permutation encodings**: `row1Equiv`, `row2Equiv`, `row3OfTriple`, `tripleOfRow3`,
  `row3Equiv`, `row3Eq`, `perm2Equiv`, `perm3Equiv`.
- **`S_3`-orbit decompositions on `Fin 3`**: `isIdem3`, `idem3Rep`, `idem3OrbitSize`,
  `idem3OrbitEquiv`, `idem3_orbit_disjoint`, `isInvol3`, `invol3Rep`, `invol3OrbitSize`,
  `invol3OrbitEquiv`, `invol3_orbit_disjoint`.
- **Orbit-fiber & two-generator classification equivalences**: `idem3FiberEquiv`,
  `idem3FiberEquivSnd`, `invol3FiberEquiv`, `fiberClassifyEquiv`, `pairActionEquiv`,
  `pairQuotientEquiv`, `pairClassifyEquiv`, `pairSmallClassifyEquiv`.

## Source correspondence

- `arXiv:2607.22946v1`, Sections 2–4: reduction of `81` action tables on `Fin 2` and `4096`
  action tables on `Fin 3` modulo conjugation under `S_2` and `S_3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Finite Row Encodings and Small-Permutation Equivalences -/

section FiniteEncodings

/-- Decode `Fin 2` into `Option (Fin 1)`. -/
def optFin1 : Fin 2 → Option (Fin 1)
  | 0 => none
  | 1 => some 0

/-- Encode `Option (Fin 1)` into `Fin 2`. -/
def fin2OfOpt1 : Option (Fin 1) → Fin 2
  | none => 0
  | some 0 => 1

/-- Explicit bijection `Fin 2 ≃ (Fin 1 → Option (Fin 1))`. -/
def row1Equiv : Fin 2 ≃ (Fin 1 → Option (Fin 1)) where
  toFun a _ := optFin1 a
  invFun r := fin2OfOpt1 (r 0)
  left_inv a := by revert a; decide
  right_inv r := by
    funext i
    have aux : ∀ o : Option (Fin 1), optFin1 (fin2OfOpt1 o) = o := by decide
    fin_cases i; exact aux _

/-- Decode `Fin 3` into `Option (Fin 2)`. -/
def optFin2 : Fin 3 → Option (Fin 2)
  | 0 => none
  | 1 => some 0
  | 2 => some 1

/-- Encode `Option (Fin 2)` into `Fin 3`. -/
def fin3OfOpt2 : Option (Fin 2) → Fin 3
  | none => 0
  | some 0 => 1
  | some 1 => 2

/-- Explicit bijection `(Fin 3 × Fin 3) ≃ (Fin 2 → Option (Fin 2))`. -/
def row2Equiv : (Fin 3 × Fin 3) ≃ (Fin 2 → Option (Fin 2)) where
  toFun c | 0 => optFin2 c.1 | 1 => optFin2 c.2
  invFun r := (fin3OfOpt2 (r 0), fin3OfOpt2 (r 1))
  left_inv c := by
    rcases c with ⟨a, b⟩
    have ha : fin3OfOpt2 (optFin2 a) = a := by revert a; decide
    have hb : fin3OfOpt2 (optFin2 b) = b := by revert b; decide
    exact Prod.ext ha hb
  right_inv r := by
    funext i
    have aux : ∀ o : Option (Fin 2), optFin2 (fin3OfOpt2 o) = o := by decide
    rcases i with ⟨_ | _ | _, hi⟩
    · exact aux _
    · exact aux _
    · omega

/-- Decode `Fin 4` into `Option (Fin 3)`. -/
def optFin3 : Fin 4 → Option (Fin 3)
  | 0 => none
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2

/-- Encode `Option (Fin 3)` into `Fin 4`. -/
def fin4OfOpt3 : Option (Fin 3) → Fin 4
  | none => 0
  | some 0 => 1
  | some 1 => 2
  | some 2 => 3

/-- Decode `Fin 4 × Fin 4 × Fin 4` into `Fin 3 → Option (Fin 3)`. -/
def row3OfTriple (c : Fin 4 × Fin 4 × Fin 4) : Fin 3 → Option (Fin 3)
  | 0 => optFin3 c.1
  | 1 => optFin3 c.2.1
  | 2 => optFin3 c.2.2

/-- Encode `Fin 3 → Option (Fin 3)` into `Fin 4 × Fin 4 × Fin 4`. -/
def tripleOfRow3 (r : Fin 3 → Option (Fin 3)) : Fin 4 × Fin 4 × Fin 4 :=
  (fin4OfOpt3 (r 0), fin4OfOpt3 (r 1), fin4OfOpt3 (r 2))

/-- Explicit bijection `(Fin 4 × Fin 4 × Fin 4) ≃ (Fin 3 → Option (Fin 3))`. -/
def row3Equiv : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 3 → Option (Fin 3)) where
  toFun := row3OfTriple
  invFun := tripleOfRow3
  left_inv c := by
    rcases c with ⟨a, b, d⟩
    have ha : fin4OfOpt3 (optFin3 a) = a := by revert a; decide
    have hb : fin4OfOpt3 (optFin3 b) = b := by revert b; decide
    have hd : fin4OfOpt3 (optFin3 d) = d := by revert d; decide
    exact Prod.ext ha (Prod.ext hb hd)
  right_inv r := by
    funext i
    have aux : ∀ o : Option (Fin 3), optFin3 (fin4OfOpt3 o) = o := by decide
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact aux _
    · exact aux _
    · exact aux _
    · omega

/-- Computable Boolean equality on `Fin 3 → Option (Fin 3)`. -/
def row3Eq (a b : Fin 3 → Option (Fin 3)) : Bool :=
  (a 0 == b 0) && (a 1 == b 1) && (a 2 == b 2)

@[simp] theorem row3Eq_eq_true_iff (a b : Fin 3 → Option (Fin 3)) :
    row3Eq a b = true ↔ a = b := by
  simp only [row3Eq, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | exact h0 | exact h1 | exact h2 | omega

/-- Explicit enumeration of `Equiv.Perm (Fin 2)`. -/
def perm2 : Fin 2 → Equiv.Perm (Fin 2)
  | 0 => 1
  | 1 => Equiv.swap 0 1

/-- Computable evaluation table for `perm2`. -/
def perm2Val : Fin 2 → Fin 2 → Fin 2
  | 0, x => x
  | 1, 0 => 1
  | 1, 1 => 0

/-- Inverse index lookup for `perm2`. -/
def perm2Inv (σ : Equiv.Perm (Fin 2)) : Fin 2 :=
  if σ 0 = 0 then 0 else 1

private theorem perm2_apply (k : Fin 2) (x : Fin 2) : perm2 k x = perm2Val k x := by
  fin_cases k <;> fin_cases x <;> simp [perm2, perm2Val]

/-- Explicit bijection `Fin 2 ≃ Equiv.Perm (Fin 2)`. -/
def perm2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := perm2
  invFun := perm2Inv
  left_inv k := by
    fin_cases k <;> simp [perm2Inv, perm2]
  right_inv σ := by
    apply Equiv.Perm.ext
    intro i
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have aux : ∀ a b : Fin 2, a ≠ b → ∀ x : Fin 2,
        perm2Val (if a = 0 then 0 else 1) x = if x = 0 then a else b := by decide
    have hfin : ∀ x : Fin 2, σ x = if x = 0 then σ 0 else σ 1 := fun x ↦ by
      rcases x with ⟨_ | _ | _, hx⟩ <;> first | rfl | omega
    have h1 : perm2 (perm2Inv σ) i = (if i = 0 then σ 0 else σ 1) :=
      (perm2_apply (perm2Inv σ) i).trans (aux (σ 0) (σ 1) h01 i)
    rw [← hfin i] at h1
    exact h1

/-- Explicit enumeration of `Equiv.Perm (Fin 3)`. -/
def perm3 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 1 2 * Equiv.swap 0 1

/-- Computable evaluation table for `perm3`. -/
def perm3Val : Fin 6 → Fin 3 → Fin 3
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 2 | 5, 1 => 0 | 5, 2 => 1

/-- Computable inverse evaluation table for `perm3`. -/
def perm3InvVal : Fin 6 → Fin 3 → Fin 3
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 0

@[simp] theorem perm3_apply (k : Fin 6) (x : Fin 3) : perm3 k x = perm3Val k x := by
  fin_cases k <;> fin_cases x <;> decide

@[simp] theorem perm3_symm_apply (k : Fin 6) (x : Fin 3) :
    (perm3 k).symm x = perm3InvVal k x := by
  have h : ∀ a : Fin 6, ∀ y : Fin 3, perm3Val a (perm3InvVal a y) = y := by decide
  exact (perm3 k).symm_apply_eq.mpr ((perm3_apply k (perm3InvVal k x)).trans (h k x)).symm

/-- Direct computable evaluation of `conjRow (perm3 k) r`. -/
def conjRow3 (k : Fin 6) (r : Fin 3 → Option (Fin 3)) (y : Fin 3) : Option (Fin 3) :=
  (r (perm3InvVal k y)).map (perm3Val k)

@[simp] theorem conjRow_perm3_eq (k : Fin 6) (r : Fin 3 → Option (Fin 3)) :
    conjRow (perm3 k) r = conjRow3 k r := by
  ext y; simp [conjRow_apply, conjRow3]

/-- Computable inverse index lookup for `perm3`. -/
def perm3InvAux (a b : Fin 3) : Fin 6 :=
  match a, b with
  | 0, 1 => 0
  | 1, 0 => 1
  | 2, 1 => 2
  | 0, 2 => 3
  | 1, 2 => 4
  | _, _ => 5

/-- Explicit bijection `Fin 6 ≃ Equiv.Perm (Fin 3)`. -/
def perm3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun := perm3
  invFun σ := perm3InvAux (σ 0) (σ 1)
  left_inv k := by
    have haux : ∀ j : Fin 6, perm3InvAux (perm3Val j 0) (perm3Val j 1) = j := by decide
    simpa [perm3_apply] using haux k
  right_inv σ := by
    ext i
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have aux : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ x : Fin 3,
        perm3Val (perm3InvAux a b) x = if x = 0 then a else if x = 1 then b else c := by decide
    have hfin : ∀ x : Fin 3, σ x = if x = 0 then σ 0 else if x = 1 then σ 1 else σ 2 := fun x ↦ by
      rcases x with ⟨_ | _ | _ | _, hx⟩ <;> first | rfl | omega
    rw [perm3_apply, aux (σ 0) (σ 1) (σ 2) h01 h02 h12 i, hfin i]

end FiniteEncodings

/-! ### Orbit Decompositions on `Fin 3` and Fiber Classification Engine -/

section OrbitDecompositions

/-- Boolean check that `r : Fin 3 → Option (Fin 3)` is idempotent (`r ∘ r = r`). -/
def isIdem3 (r : Fin 3 → Option (Fin 3)) : Bool :=
  (compOpt r r 0 == r 0) && (compOpt r r 1 == r 1) && (compOpt r r 2 == r 2)

theorem isIdem3_iff {r : Fin 3 → Option (Fin 3)} :
    isIdem3 r = true ↔ ∀ x : Fin 3, compOpt r r x = r x := by
  simp only [isIdem3, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ x ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> first | exact h0 | exact h1 | exact h2 | omega

theorem isIdem3_conjRow {σ : Equiv.Perm (Fin 3)} {r : Fin 3 → Option (Fin 3)} :
    isIdem3 (conjRow σ r) = isIdem3 r := by
  rw [Bool.eq_iff_iff, isIdem3_iff, isIdem3_iff]
  constructor
  · intro h x
    have hx := h (σ x)
    have h1 := congrFun (conjRow_compOpt σ r r) (σ x)
    rw [← h1] at hx
    simp only [conjRow_apply, Equiv.symm_apply_apply] at hx
    cases hrx : compOpt r r x <;> cases hry : r x
    · rfl
    · rw [hrx, hry] at hx; cases hx
    · rw [hrx, hry] at hx; cases hx
    · rw [hrx, hry] at hx
      exact congrArg some (σ.injective (Option.some.inj hx))
  · intro h y
    have h1 := congrFun (conjRow_compOpt σ r r) y
    rw [← h1]
    change conjRow σ (compOpt r r) y = conjRow σ r y
    simp only [conjRow_apply, h (σ.symm y)]

/-- Seven canonical `S_3`-orbit representatives of idempotent partial maps on `Fin 3`. -/
def idem3Rep : Fin 7 → (Fin 3 → Option (Fin 3))
  | 0 => fun _ ↦ none
  | 1 => fun | 0 => none | 1 => none | 2 => some 2
  | 2 => fun | 0 => none | 1 => some 1 | 2 => some 1
  | 3 => fun | 0 => none | 1 => some 1 | 2 => some 2
  | 4 => fun _ ↦ some 0
  | 5 => fun | 0 => some 0 | 1 => some 0 | 2 => some 2
  | 6 => fun x ↦ some x

/-- Size of each of the `7` idempotent `S_3`-orbits on `Fin 3`. -/
def idem3OrbitSize : Fin 7 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 3
  | 4 => 3
  | 5 => 6
  | 6 => 1

/-- Explicit permutation transporting `idem3Rep j` to the `k`-th member of its orbit. -/
def idem3OrbitPerm (j : Fin 7) (k : Fin (idem3OrbitSize j)) : Fin 6 :=
  match j, k.val with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 3 | 1, _ => 2
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5 | 2, _ => 2
  | 3, 0 => 0 | 3, 1 => 1 | 3, _ => 2
  | 4, 0 => 0 | 4, 1 => 1 | 4, _ => 2
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 5 | 5, 3 => 2 | 5, 4 => 1 | 5, _ => 4
  | 6, _ => 0

/-- Computable decoder mapping an idempotent partial map on `Fin 3` to its `(orbit, index)`
coordinates. -/
def idem3DecodeAux (r : Fin 3 → Option (Fin 3)) :
    Option (Σ j : Fin 7, Fin (idem3OrbitSize j)) :=
  (List.finRange 7).findSome? fun j ↦
    (List.finRange (idem3OrbitSize j)).findSome? fun k ↦
      if row3Eq (conjRow3 (idem3OrbitPerm j k) (idem3Rep j)) r then some ⟨j, k⟩ else none

private lemma idem3_decode_encode (p : Σ j : Fin 7, Fin (idem3OrbitSize j)) :
    idem3DecodeAux (conjRow3 (idem3OrbitPerm p.1 p.2) (idem3Rep p.1)) = some p := by
  rcases p with ⟨j, k⟩
  fin_cases j <;> revert k <;> decide

private lemma idem3_encode_decode_isSome (c : Fin 4 × Fin 4 × Fin 4)
    (hc : isIdem3 (row3OfTriple c) = true) :
    (idem3DecodeAux (row3OfTriple c)).isSome = true := by
  revert c hc; decide

private lemma idem3_decode_eq_some_imp {r : Fin 3 → Option (Fin 3)}
    {p : Σ j : Fin 7, Fin (idem3OrbitSize j)} (h : idem3DecodeAux r = some p) :
    conjRow3 (idem3OrbitPerm p.1 p.2) (idem3Rep p.1) = r := by
  simp only [idem3DecodeAux, List.findSome?_eq_some_iff] at h
  obtain ⟨_, j, _, _, hj, -⟩ := h
  obtain ⟨_, k, _, _, hk, -⟩ := hj
  split_ifs at hk with hcmp
  · cases Option.some.inj hk
    exact (row3Eq_eq_true_iff _ _).mp hcmp

private lemma idem3Rep_isIdem3 (q : Fin 7) : isIdem3 (idem3Rep q) = true := by
  revert q; decide

/-- Orbit-representative bijection for all `23` idempotent partial maps on `Fin 3`. -/
def idem3OrbitEquiv :
    (Σ j : Fin 7, Fin (idem3OrbitSize j)) ≃
      { r : Fin 3 → Option (Fin 3) // isIdem3 r = true } where
  toFun p := ⟨conjRow (perm3 (idem3OrbitPerm p.1 p.2)) (idem3Rep p.1), by
    rw [isIdem3_conjRow]; exact idem3Rep_isIdem3 p.1⟩
  invFun r := (idem3DecodeAux r.1).get <| by
    have hr : row3OfTriple (tripleOfRow3 r.1) = r.1 := row3Equiv.right_inv r.1
    have hc : isIdem3 (row3OfTriple (tripleOfRow3 r.1)) = true := by
      rw [hr]; exact r.2
    simpa only [hr] using idem3_encode_decode_isSome (tripleOfRow3 r.1) hc
  left_inv p := by
    have h : idem3DecodeAux (conjRow (perm3 (idem3OrbitPerm p.1 p.2)) (idem3Rep p.1)) = some p := by
      rw [conjRow_perm3_eq]; exact idem3_decode_encode p
    exact Option.get_of_eq_some _ h
  right_inv r := by
    have hr : row3OfTriple (tripleOfRow3 r.1) = r.1 := row3Equiv.right_inv r.1
    have hc : isIdem3 (row3OfTriple (tripleOfRow3 r.1)) = true := by
      rw [hr]; exact r.2
    have hsome : (idem3DecodeAux r.1).isSome = true := by
      simpa only [hr] using idem3_encode_decode_isSome (tripleOfRow3 r.1) hc
    have hdec := idem3_decode_eq_some_imp (Option.some_get hsome).symm
    apply Subtype.ext
    funext x
    change conjRow (perm3 (idem3OrbitPerm _ _)) (idem3Rep _) x = r.1 x
    rw [conjRow_perm3_eq]
    exact congrFun hdec x

theorem idem3_orbit_disjoint (j₁ j₂ : Fin 7) (σ : Equiv.Perm (Fin 3))
    (h : conjRow σ (idem3Rep j₁) = idem3Rep j₂) : j₁ = j₂ := by
  obtain ⟨τ, rfl⟩ := perm3Equiv.surjective σ
  change conjRow (perm3 τ) (idem3Rep j₁) = idem3Rep j₂ at h
  rw [conjRow_perm3_eq] at h
  have haux : ∀ a b : Fin 7, ∀ k : Fin 6, conjRow3 k (idem3Rep a) = idem3Rep b → a = b := by
    decide
  exact haux j₁ j₂ τ h

/-- Boolean check that `r : Fin 3 → Option (Fin 3)` is an involution (`r ∘ r = some`). -/
def isInvol3 (r : Fin 3 → Option (Fin 3)) : Bool :=
  (compOpt r r 0 == some 0) && (compOpt r r 1 == some 1) && (compOpt r r 2 == some 2)

theorem isInvol3_iff {r : Fin 3 → Option (Fin 3)} :
    isInvol3 r = true ↔ ∀ x : Fin 3, compOpt r r x = some x := by
  simp only [isInvol3, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ x ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> first | exact h0 | exact h1 | exact h2 | omega

theorem isInvol3_conjRow {σ : Equiv.Perm (Fin 3)} {r : Fin 3 → Option (Fin 3)} :
    isInvol3 (conjRow σ r) = isInvol3 r := by
  rw [Bool.eq_iff_iff, isInvol3_iff, isInvol3_iff]
  constructor
  · intro h x
    have hx := h (σ x)
    have h1 := congrFun (conjRow_compOpt σ r r) (σ x)
    rw [← h1] at hx
    simp only [conjRow_apply, Equiv.symm_apply_apply] at hx
    cases hrx : compOpt r r x with
    | none => rw [hrx] at hx; cases hx
    | some z =>
      rw [hrx, Option.map_some, Option.some.injEq] at hx
      exact congrArg some (σ.injective hx)
  · intro h y
    have h1 := congrFun (conjRow_compOpt σ r r) y
    rw [← h1]
    change conjRow σ (compOpt r r) y = some y
    simp only [conjRow_apply, h (σ.symm y), Option.map_some, Equiv.apply_symm_apply]

/-- Two canonical `S_3`-orbit representatives of involutions on `Fin 3` (`id` and `swap 0 1`). -/
def invol3Rep : Fin 2 → (Fin 3 → Option (Fin 3))
  | 0 => fun x ↦ some x
  | 1 => fun | 0 => some 1 | 1 => some 0 | 2 => some 2

/-- Sizes of the two involution `S_3`-orbits on `Fin 3` (`1` and `3`). -/
def invol3OrbitSize : Fin 2 → ℕ
  | 0 => 1
  | 1 => 3

/-- Explicit permutation transporting `invol3Rep j` to the `k`-th member of its orbit. -/
def invol3OrbitPerm (j : Fin 2) (k : Fin (invol3OrbitSize j)) : Fin 6 :=
  match j, k.val with
  | 0, _ => 0
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, _ => 2

/-- Computable decoder mapping an involution on `Fin 3` to its `(orbit, index)` coordinates. -/
def invol3DecodeAux (r : Fin 3 → Option (Fin 3)) :
    Option (Σ j : Fin 2, Fin (invol3OrbitSize j)) :=
  (List.finRange 2).findSome? fun j ↦
    (List.finRange (invol3OrbitSize j)).findSome? fun k ↦
      if row3Eq (conjRow3 (invol3OrbitPerm j k) (invol3Rep j)) r then some ⟨j, k⟩ else none

private lemma invol3_decode_encode (p : Σ j : Fin 2, Fin (invol3OrbitSize j)) :
    invol3DecodeAux (conjRow3 (invol3OrbitPerm p.1 p.2) (invol3Rep p.1)) = some p := by
  rcases p with ⟨j, k⟩
  fin_cases j <;> revert k <;> decide

private lemma invol3_encode_decode_isSome (c : Fin 4 × Fin 4 × Fin 4)
    (hc : isInvol3 (row3OfTriple c) = true) :
    (invol3DecodeAux (row3OfTriple c)).isSome = true := by
  revert c hc; decide

private lemma invol3_decode_eq_some_imp {r : Fin 3 → Option (Fin 3)}
    {p : Σ j : Fin 2, Fin (invol3OrbitSize j)} (h : invol3DecodeAux r = some p) :
    conjRow3 (invol3OrbitPerm p.1 p.2) (invol3Rep p.1) = r := by
  simp only [invol3DecodeAux, List.findSome?_eq_some_iff] at h
  obtain ⟨_, j, _, _, hj, -⟩ := h
  obtain ⟨_, k, _, _, hk, -⟩ := hj
  split_ifs at hk with hcmp
  · cases Option.some.inj hk
    exact (row3Eq_eq_true_iff _ _).mp hcmp

private lemma invol3Rep_isInvol3 (q : Fin 2) : isInvol3 (invol3Rep q) = true := by
  revert q; decide

/-- Orbit-representative bijection for all `4` involutions on `Fin 3`. -/
def invol3OrbitEquiv :
    (Σ j : Fin 2, Fin (invol3OrbitSize j)) ≃
      { r : Fin 3 → Option (Fin 3) // isInvol3 r = true } where
  toFun p := ⟨conjRow (perm3 (invol3OrbitPerm p.1 p.2)) (invol3Rep p.1), by
    rw [isInvol3_conjRow]; exact invol3Rep_isInvol3 p.1⟩
  invFun r := (invol3DecodeAux r.1).get <| by
    have hr : row3OfTriple (tripleOfRow3 r.1) = r.1 := row3Equiv.right_inv r.1
    have hc : isInvol3 (row3OfTriple (tripleOfRow3 r.1)) = true := by
      rw [hr]; exact r.2
    simpa only [hr] using invol3_encode_decode_isSome (tripleOfRow3 r.1) hc
  left_inv p := by
    have h : invol3DecodeAux (conjRow (perm3 (invol3OrbitPerm p.1 p.2)) (invol3Rep p.1)) =
        some p := by
      rw [conjRow_perm3_eq]; exact invol3_decode_encode p
    exact Option.get_of_eq_some _ h
  right_inv r := by
    have hr : row3OfTriple (tripleOfRow3 r.1) = r.1 := row3Equiv.right_inv r.1
    have hc : isInvol3 (row3OfTriple (tripleOfRow3 r.1)) = true := by
      rw [hr]; exact r.2
    have hsome : (invol3DecodeAux r.1).isSome = true := by
      simpa only [hr] using invol3_encode_decode_isSome (tripleOfRow3 r.1) hc
    have hdec := invol3_decode_eq_some_imp (Option.some_get hsome).symm
    apply Subtype.ext
    funext x
    change conjRow (perm3 (invol3OrbitPerm _ _)) (invol3Rep _) x = r.1 x
    rw [conjRow_perm3_eq]
    exact congrFun hdec x

theorem invol3_orbit_disjoint (j₁ j₂ : Fin 2) (σ : Equiv.Perm (Fin 3))
    (h : conjRow σ (invol3Rep j₁) = invol3Rep j₂) : j₁ = j₂ := by
  obtain ⟨τ, rfl⟩ := perm3Equiv.surjective σ
  change conjRow (perm3 τ) (invol3Rep j₁) = invol3Rep j₂ at h
  rw [conjRow_perm3_eq] at h
  have haux : ∀ a b : Fin 2, ∀ k : Fin 6, conjRow3 k (invol3Rep a) = invol3Rep b → a = b := by
    decide
  exact haux j₁ j₂ τ h

/-- Orbit-fiber equivalence for counting valid pairs `(r₁, r₂)` on `Fin 3` whenever `P r₁ r₂` is
conjugation-invariant and forces `isIdem3 r₁ = true`. -/
noncomputable def idem3FiberEquiv
    (P : (Fin 3 → Option (Fin 3)) → (Fin 3 → Option (Fin 3)) → Bool)
    (hconj : ∀ σ r₁ r₂, P (conjRow σ r₁) (conjRow σ r₂) = P r₁ r₂)
    (hidem : ∀ r₁ r₂, P r₁ r₂ = true → isIdem3 r₁ = true) :
    { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true } ≃
      Σ j : Fin 7, Fin (idem3OrbitSize j) ×
        { c : Fin 4 × Fin 4 × Fin 4 // P (idem3Rep j) (row3OfTriple c) = true } where
  toFun p :=
    let q := idem3OrbitEquiv.symm ⟨p.1.1, hidem p.1.1 p.1.2 p.2⟩
    let σ := perm3 (idem3OrbitPerm q.1 q.2)
    ⟨q.1, q.2, tripleOfRow3 (conjRow σ⁻¹ p.1.2), by
      have h1 : conjRow σ (idem3Rep q.1) = p.1.1 :=
        congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨p.1.1, hidem p.1.1 p.1.2 p.2⟩)
      have h1' : idem3Rep q.1 = conjRow σ⁻¹ p.1.1 := (conjRow_eq_iff σ _ _).mp h1
      have h2 : row3OfTriple (tripleOfRow3 (conjRow σ⁻¹ p.1.2)) = conjRow σ⁻¹ p.1.2 :=
        row3Equiv.right_inv _
      rw [h2, h1', hconj σ⁻¹ p.1.1 p.1.2]
      exact p.2⟩
  invFun s :=
    let σ := perm3 (idem3OrbitPerm s.1 s.2.1)
    ⟨(conjRow σ (idem3Rep s.1), conjRow σ (row3OfTriple s.2.2.1)), by
      rw [hconj]; exact s.2.2.2⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨p.1.1, hidem p.1.1 p.1.2 p.2⟩)
    · dsimp only
      rw [show row3OfTriple (tripleOfRow3 _) = _ from row3Equiv.right_inv _, conjRow_conjRow_symm]
  right_inv s := by
    rcases s with ⟨j, k, ⟨c, hc⟩⟩
    dsimp only
    let r₁ := conjRow (perm3 (idem3OrbitPerm j k)) (idem3Rep j)
    have hr₁ : isIdem3 r₁ = true := by
      change isIdem3 (conjRow (perm3 (idem3OrbitPerm j k)) (idem3Rep j)) = true
      rw [isIdem3_conjRow]; exact idem3Rep_isIdem3 j
    have hq : idem3OrbitEquiv.symm ⟨r₁, hr₁⟩ = ⟨j, k⟩ := idem3OrbitEquiv.left_inv ⟨j, k⟩
    have hj : (idem3OrbitEquiv.symm ⟨r₁, hr₁⟩).1 = j := congrArg Sigma.fst hq
    refine Sigma.ext hj ?_
    have hjk : ∀ (q : Σ i : Fin 7, Fin (idem3OrbitSize i))
        (heq : q = ⟨j, k⟩) (hproof : P (idem3Rep q.1)
          (row3OfTriple (tripleOfRow3 (conjRow (perm3 (idem3OrbitPerm q.1 q.2))⁻¹
            (conjRow (perm3 (idem3OrbitPerm j k)) (row3OfTriple c))))) = true),
        HEq (q.2, (⟨tripleOfRow3 (conjRow (perm3 (idem3OrbitPerm q.1 q.2))⁻¹
          (conjRow (perm3 (idem3OrbitPerm j k)) (row3OfTriple c))), hproof⟩ :
          { c : Fin 4 × Fin 4 × Fin 4 // P (idem3Rep q.1) (row3OfTriple c) = true }))
          (k, (⟨c, hc⟩ :
            { c : Fin 4 × Fin 4 × Fin 4 // P (idem3Rep j) (row3OfTriple c) = true })) := by
      rintro q rfl hproof
      refine heq_of_eq (Prod.ext rfl (Subtype.ext ?_))
      dsimp only
      rw [conjRow_symm_conjRow]
      exact row3Equiv.left_inv c
    exact hjk _ hq _

/-- Second-coordinate orbit-fiber equivalence for counting valid pairs `(r₁, r₂)` on `Fin 3`
whenever `P r₁ r₂` is conjugation-invariant and forces `isIdem3 r₂ = true`. -/
noncomputable def idem3FiberEquivSnd
    (P : (Fin 3 → Option (Fin 3)) → (Fin 3 → Option (Fin 3)) → Bool)
    (hconj : ∀ σ r₁ r₂, P (conjRow σ r₁) (conjRow σ r₂) = P r₁ r₂)
    (hidem : ∀ r₁ r₂, P r₁ r₂ = true → isIdem3 r₂ = true) :
    { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true } ≃
      Σ j : Fin 7, Fin (idem3OrbitSize j) ×
        { c : Fin 4 × Fin 4 × Fin 4 // P (row3OfTriple c) (idem3Rep j) = true } :=
  (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun _ ↦ Iff.rfl).trans
    (idem3FiberEquiv (fun a b ↦ P b a) (fun σ a b ↦ hconj σ b a) (fun a b h ↦ hidem b a h))

/-- Orbit-fiber equivalence for counting valid pairs `(r₁, r₂)` on `Fin 3` whenever `P r₁ r₂` is
conjugation-invariant and forces `isInvol3 r₁ = true`. -/
noncomputable def invol3FiberEquiv
    (P : (Fin 3 → Option (Fin 3)) → (Fin 3 → Option (Fin 3)) → Bool)
    (hconj : ∀ σ r₁ r₂, P (conjRow σ r₁) (conjRow σ r₂) = P r₁ r₂)
    (hinvol : ∀ r₁ r₂, P r₁ r₂ = true → isInvol3 r₁ = true) :
    { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true } ≃
      Σ j : Fin 2, Fin (invol3OrbitSize j) ×
        { c : Fin 4 × Fin 4 × Fin 4 // P (invol3Rep j) (row3OfTriple c) = true } where
  toFun p :=
    let q := invol3OrbitEquiv.symm ⟨p.1.1, hinvol p.1.1 p.1.2 p.2⟩
    let σ := perm3 (invol3OrbitPerm q.1 q.2)
    ⟨q.1, q.2, tripleOfRow3 (conjRow σ⁻¹ p.1.2), by
      have h1 : conjRow σ (invol3Rep q.1) = p.1.1 :=
        congrArg Subtype.val (invol3OrbitEquiv.right_inv ⟨p.1.1, hinvol p.1.1 p.1.2 p.2⟩)
      have h1' : invol3Rep q.1 = conjRow σ⁻¹ p.1.1 := (conjRow_eq_iff σ _ _).mp h1
      have h2 : row3OfTriple (tripleOfRow3 (conjRow σ⁻¹ p.1.2)) = conjRow σ⁻¹ p.1.2 :=
        row3Equiv.right_inv _
      rw [h2, h1', hconj σ⁻¹ p.1.1 p.1.2]
      exact p.2⟩
  invFun s :=
    let σ := perm3 (invol3OrbitPerm s.1 s.2.1)
    ⟨(conjRow σ (invol3Rep s.1), conjRow σ (row3OfTriple s.2.2.1)), by
      rw [hconj]; exact s.2.2.2⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val (invol3OrbitEquiv.right_inv ⟨p.1.1, hinvol p.1.1 p.1.2 p.2⟩)
    · dsimp only
      rw [show row3OfTriple (tripleOfRow3 _) = _ from row3Equiv.right_inv _, conjRow_conjRow_symm]
  right_inv s := by
    rcases s with ⟨j, k, ⟨c, hc⟩⟩
    dsimp only
    let r₁ := conjRow (perm3 (invol3OrbitPerm j k)) (invol3Rep j)
    have hr₁ : isInvol3 r₁ = true := by
      change isInvol3 (conjRow (perm3 (invol3OrbitPerm j k)) (invol3Rep j)) = true
      rw [isInvol3_conjRow]; exact invol3Rep_isInvol3 j
    have hq : invol3OrbitEquiv.symm ⟨r₁, hr₁⟩ = ⟨j, k⟩ := invol3OrbitEquiv.left_inv ⟨j, k⟩
    have hj : (invol3OrbitEquiv.symm ⟨r₁, hr₁⟩).1 = j := congrArg Sigma.fst hq
    refine Sigma.ext hj ?_
    have hjk : ∀ (q : Σ i : Fin 2, Fin (invol3OrbitSize i))
        (heq : q = ⟨j, k⟩) (hproof : P (invol3Rep q.1)
          (row3OfTriple (tripleOfRow3 (conjRow (perm3 (invol3OrbitPerm q.1 q.2))⁻¹
            (conjRow (perm3 (invol3OrbitPerm j k)) (row3OfTriple c))))) = true),
        HEq (q.2, (⟨tripleOfRow3 (conjRow (perm3 (invol3OrbitPerm q.1 q.2))⁻¹
          (conjRow (perm3 (invol3OrbitPerm j k)) (row3OfTriple c))), hproof⟩ :
          { c : Fin 4 × Fin 4 × Fin 4 // P (invol3Rep q.1) (row3OfTriple c) = true }))
          (k, (⟨c, hc⟩ :
            { c : Fin 4 × Fin 4 × Fin 4 // P (invol3Rep j) (row3OfTriple c) = true })) := by
      rintro q rfl hproof
      refine heq_of_eq (Prod.ext rfl (Subtype.ext ?_))
      dsimp only
      rw [conjRow_symm_conjRow]
      exact row3Equiv.left_inv c
    exact hjk _ hq _

/-- General classification equivalence for quotienting valid pairs
`p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3))` modulo conjugation when each orbit
fiber `j : Fin m` (`rep : Fin m → Fin 3 → Option (Fin 3)`) is classified by `fiberReps j`. -/
noncomputable def fiberClassifyEquiv
    {m : ℕ} (rep : Fin m → (Fin 3 → Option (Fin 3)))
    (P : (Fin 3 → Option (Fin 3)) → (Fin 3 → Option (Fin 3)) → Bool)
    (hdisj : ∀ j₁ j₂ : Fin m, ∀ σ : Equiv.Perm (Fin 3), conjRow σ (rep j₁) = rep j₂ → j₁ = j₂)
    (fiberReps : Fin m → List (Fin 3 → Option (Fin 3)))
    (hmem_valid : ∀ j : Fin m, ∀ r₂ ∈ fiberReps j, P (rep j) r₂ = true)
    (hsurj : ∀ p : { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true },
      ∃ (j : Fin m) (k : Fin (fiberReps j).length) (σ : Equiv.Perm (Fin 3)),
        conjRow σ p.1.1 = rep j ∧ conjRow σ p.1.2 = (fiberReps j)[k])
    (hinj : ∀ (j : Fin m) (k₁ k₂ : Fin (fiberReps j).length) (σ : Equiv.Perm (Fin 3)),
      conjRow σ (rep j) = rep j → conjRow σ (fiberReps j)[k₁] = (fiberReps j)[k₂] → k₁ = k₂) :
    Quotient (Setoid.mk
      (fun a b : { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true } ↦
        ∃ σ : Equiv.Perm (Fin 3), conjRow σ a.1.1 = b.1.1 ∧ conjRow σ a.1.2 = b.1.2)
      ⟨fun a ↦ ⟨1, conjRow_one _, conjRow_one _⟩,
       fun ⟨σ, h1, h2⟩ ↦
         ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h1).symm, ((conjRow_eq_iff σ _ _).mp h2).symm⟩,
       fun ⟨σ₁, h11, h12⟩ ⟨σ₂, h21, h22⟩ ↦ ⟨σ₂ * σ₁,
         by rw [conjRow_mul, h11, h21], by rw [conjRow_mul, h12, h22]⟩⟩) ≃
      Σ j : Fin m, Fin (fiberReps j).length := by
  classical
  refine ⟨Quotient.lift
      (fun p ↦ ⟨(hsurj p).choose, (hsurj p).choose_spec.choose⟩) ?_,
    fun s ↦ Quotient.mk _ ⟨(rep s.1, (fiberReps s.1)[s.2]), hmem_valid s.1 _ (List.get_mem _ _)⟩,
    ?_, ?_⟩
  · rintro a b ⟨σ, h1, h2⟩
    obtain ⟨σa, ha1, ha2⟩ := (hsurj a).choose_spec.choose_spec
    obtain ⟨σb, hb1, hb2⟩ := (hsurj b).choose_spec.choose_spec
    have hj : (hsurj a).choose = (hsurj b).choose := by
      refine hdisj _ _ (σb * σ * σa⁻¹) ?_
      rw [conjRow_mul, conjRow_mul]
      have h1a : conjRow σa⁻¹ (rep (hsurj a).choose) = a.1.1 :=
        ((conjRow_eq_iff σa _ _).mp ha1).symm
      rw [h1a, h1, hb1]
    refine Sigma.ext hj ?_
    have hk : ∀ (ja jb : Fin m) (heq : ja = jb)
        (ka : Fin (fiberReps ja).length) (kb : Fin (fiberReps jb).length)
        (σa σb : Equiv.Perm (Fin 3))
        (ha1 : conjRow σa a.1.1 = rep ja) (ha2 : conjRow σa a.1.2 = (fiberReps ja)[ka])
        (hb1 : conjRow σb b.1.1 = rep jb) (hb2 : conjRow σb b.1.2 = (fiberReps jb)[kb]),
        HEq ka kb := by
      rintro ja _ rfl ka kb σa σb ha1 ha2 hb1 hb2
      refine heq_of_eq (hinj ja ka kb (σb * σ * σa⁻¹) ?_ ?_)
      · rw [conjRow_mul, conjRow_mul, ((conjRow_eq_iff σa _ _).mp ha1).symm, h1, hb1]
      · rw [conjRow_mul, conjRow_mul, ((conjRow_eq_iff σa _ _).mp ha2).symm, h2, hb2]
    exact hk _ _ hj _ _ σa σb ha1 ha2 hb1 hb2
  · intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    apply Quotient.sound
    obtain ⟨σ, h1, h2⟩ := (hsurj p).choose_spec.choose_spec
    exact ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h1).symm, ((conjRow_eq_iff σ _ _).mp h2).symm⟩
  · intro s
    rcases s with ⟨j, k⟩
    let p : { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true } :=
      ⟨(rep j, (fiberReps j)[k]), hmem_valid j _ (List.get_mem _ _)⟩
    obtain ⟨σ, h1, h2⟩ := (hsurj p).choose_spec.choose_spec
    have hj : (hsurj p).choose = j := (hdisj _ _ σ h1).symm
    refine Sigma.ext hj ?_
    have hk : ∀ (ja : Fin m) (heq : ja = j)
        (ka : Fin (fiberReps ja).length)
        (σ : Equiv.Perm (Fin 3))
        (h1 : conjRow σ (rep j) = rep ja)
        (h2 : conjRow σ (fiberReps j)[k] = (fiberReps ja)[ka]),
        HEq ka k := by
      rintro ja rfl ka σ h1 h2
      exact heq_of_eq (hinj ja k ka σ h1 h2).symm
    exact hk _ hj _ σ h1 (by simpa [p] using h2)

end OrbitDecompositions

/-! ### Generic Two-Generator Pair Model for Order-3 Non-Group Monoids -/

section PairActionModel

/-- Equivalence between `PartialMonoidAction M (Fin n)` and conjugation-equivariant pairs
`(r₁, r₂)` when `M` is generated by two non-identity elements `g₁, g₂` whose action-table rules
are captured by `P r₁ r₂ = true`. -/
noncomputable def pairActionEquiv {M : Type*} [Monoid M] (g₁ g₂ : M) {n : ℕ}
    (tableOfPair : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) →
      M → Fin n → Option (Fin n))
    (P : (Fin n → Option (Fin n)) → (Fin n → Option (Fin n)) → Bool)
    (htab_eval : ∀ p, tableOfPair p g₁ = p.1 ∧ tableOfPair p g₂ = p.2)
    (htab_valid : ∀ p, IsActionTable M n (tableOfPair p) ↔ P p.1 p.2 = true)
    (htab_reconstruct : ∀ α : PartialMonoidAction M (Fin n),
      tableOfPair (toActionTable α g₁, toActionTable α g₂) = toActionTable α) :
    PartialMonoidAction M (Fin n) ≃
      { p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) // P p.1 p.2 = true } where
  toFun α := ⟨(toActionTable α g₁, toActionTable α g₂),
    (htab_valid _).mp (by rw [htab_reconstruct α]; exact toActionTable_isActionTable α)⟩
  invFun p := ofActionTable (tableOfPair p.1) ((htab_valid p.1).mpr p.2)
  left_inv α := PartialMonoidAction.ext_mem fun m x y ↦ by
    rw [mem_act_ofActionTable_iff, htab_reconstruct α, toActionTable_eq_some_iff]
  right_inv p := Subtype.ext <| Prod.ext
    (funext fun x ↦ by
      cases h : p.1.1 x with
      | none =>
        by_contra hne
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
        have hy' := (toActionTable_eq_some_iff _).mp hy
        rw [mem_act_ofActionTable_iff, (htab_eval p.1).1, h] at hy'
        cases hy'
      | some y =>
        exact (toActionTable_eq_some_iff _).mpr
          ((mem_act_ofActionTable_iff _ _).mpr ((htab_eval p.1).1 ▸ h)))
    (funext fun x ↦ by
      cases h : p.1.2 x with
      | none =>
        by_contra hne
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
        have hy' := (toActionTable_eq_some_iff _).mp hy
        rw [mem_act_ofActionTable_iff, (htab_eval p.1).2, h] at hy'
        cases hy'
      | some y =>
        exact (toActionTable_eq_some_iff _).mpr
          ((mem_act_ofActionTable_iff _ _).mpr ((htab_eval p.1).2 ▸ h)))

@[simp] theorem pairActionEquiv_symm_apply {M : Type*} [Monoid M] (g₁ g₂ : M) {n : ℕ}
    (tableOfPair : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) →
      M → Fin n → Option (Fin n))
    (P : (Fin n → Option (Fin n)) → (Fin n → Option (Fin n)) → Bool)
    (htab_eval : ∀ p, tableOfPair p g₁ = p.1 ∧ tableOfPair p g₂ = p.2)
    (htab_valid : ∀ p, IsActionTable M n (tableOfPair p) ↔ P p.1 p.2 = true)
    (htab_reconstruct : ∀ α : PartialMonoidAction M (Fin n),
      tableOfPair (toActionTable α g₁, toActionTable α g₂) = toActionTable α)
    (p : { p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) // P p.1 p.2 = true }) :
    (pairActionEquiv g₁ g₂ tableOfPair P htab_eval htab_valid htab_reconstruct).symm p =
      ofActionTable (tableOfPair p.1) ((htab_valid p.1).mpr p.2) := rfl

/-- Equivalence between `Quotient (isoSetoid M (Fin n))` and conjugation quotient of valid pairs
`(r₁, r₂)` under `Equiv.Perm (Fin n)`. -/
noncomputable def pairQuotientEquiv {M : Type*} [Monoid M] (g₁ g₂ : M) {n : ℕ}
    (tableOfPair : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) →
      M → Fin n → Option (Fin n))
    (P : (Fin n → Option (Fin n)) → (Fin n → Option (Fin n)) → Bool)
    (htab_eval : ∀ p, tableOfPair p g₁ = p.1 ∧ tableOfPair p g₂ = p.2)
    (htab_valid : ∀ p, IsActionTable M n (tableOfPair p) ↔ P p.1 p.2 = true)
    (htab_reconstruct : ∀ α : PartialMonoidAction M (Fin n),
      tableOfPair (toActionTable α g₁, toActionTable α g₂) = toActionTable α)
    (hconj : ∀ σ p, conjTable σ (tableOfPair p) = tableOfPair (conjRow σ p.1, conjRow σ p.2)) :
    Quotient (isoSetoid M (Fin n)) ≃
      Quotient (Setoid.mk
        (fun a b : { p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) // P p.1 p.2 = true } ↦
          ∃ σ : Equiv.Perm (Fin n), conjRow σ a.1.1 = b.1.1 ∧ conjRow σ a.1.2 = b.1.2)
        ⟨fun a ↦ ⟨1, conjRow_one _, conjRow_one _⟩,
         fun ⟨σ, h1, h2⟩ ↦
           ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h1).symm, ((conjRow_eq_iff σ _ _).mp h2).symm⟩,
         fun ⟨σ₁, h11, h12⟩ ⟨σ₂, h21, h22⟩ ↦ ⟨σ₂ * σ₁,
           by rw [conjRow_mul, h11, h21], by rw [conjRow_mul, h12, h22]⟩⟩) := by
  let e := pairActionEquiv g₁ g₂ tableOfPair P htab_eval htab_valid htab_reconstruct
  refine Quotient.congr e fun α β ↦ ?_
  change Nonempty (PartialMonoidAction.Equiv α β) ↔
    ∃ σ : Equiv.Perm (Fin n),
      conjRow σ (e α).1.1 = (e β).1.1 ∧ conjRow σ (e α).1.2 = (e β).1.2
  have hα : Nonempty (PartialMonoidAction.Equiv α (e.symm (e α))) :=
    ⟨equivOfEq (e.left_inv α).symm⟩
  have hβ : Nonempty (PartialMonoidAction.Equiv β (e.symm (e β))) :=
    ⟨equivOfEq (e.left_inv β).symm⟩
  have hiff : Nonempty (PartialMonoidAction.Equiv α β) ↔
      Nonempty (PartialMonoidAction.Equiv (e.symm (e α)) (e.symm (e β))) := by
    obtain ⟨e₁⟩ := hα; obtain ⟨e₂⟩ := hβ
    exact ⟨fun ⟨φ⟩ ↦ ⟨e₁.symm.trans (φ.trans e₂)⟩, fun ⟨ψ⟩ ↦ ⟨e₁.trans (ψ.trans e₂.symm)⟩⟩
  rw [hiff]
  change Nonempty (PartialMonoidAction.Equiv
      (ofActionTable (tableOfPair (e α).1) ((htab_valid (e α).1).mpr (e α).2))
      (ofActionTable (tableOfPair (e β).1) ((htab_valid (e β).1).mpr (e β).2))) ↔ _
  rw [nonempty_equiv_ofActionTable_iff]
  refine exists_congr fun σ ↦ ?_
  rw [hconj σ]
  constructor
  · intro h
    have h1 := congrArg (fun t ↦ t g₁) h
    have h2 := congrArg (fun t ↦ t g₂) h
    rw [(htab_eval _).1, (htab_eval _).1] at h1
    rw [(htab_eval _).2, (htab_eval _).2] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact congrArg tableOfPair (Prod.ext h1 h2)

/-- Direct classification bijection
`Quotient (isoSetoid M (Fin 3)) ≃ Σ j : Fin m, Fin (fiberReps j).length`
combining `pairQuotientEquiv` and `fiberClassifyEquiv`. -/
noncomputable def pairClassifyEquiv {M : Type*} [Monoid M] (g₁ g₂ : M)
    (tableOfPair : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) →
      M → Fin 3 → Option (Fin 3))
    (P : (Fin 3 → Option (Fin 3)) → (Fin 3 → Option (Fin 3)) → Bool)
    (htab_eval : ∀ p, tableOfPair p g₁ = p.1 ∧ tableOfPair p g₂ = p.2)
    (htab_valid : ∀ p, IsActionTable M 3 (tableOfPair p) ↔ P p.1 p.2 = true)
    (htab_reconstruct : ∀ α : PartialMonoidAction M (Fin 3),
      tableOfPair (toActionTable α g₁, toActionTable α g₂) = toActionTable α)
    (hconj : ∀ σ p, conjTable σ (tableOfPair p) = tableOfPair (conjRow σ p.1, conjRow σ p.2))
    {m : ℕ} (rep : Fin m → (Fin 3 → Option (Fin 3)))
    (hdisj : ∀ j₁ j₂ : Fin m, ∀ σ : Equiv.Perm (Fin 3), conjRow σ (rep j₁) = rep j₂ → j₁ = j₂)
    (fiberReps : Fin m → List (Fin 3 → Option (Fin 3)))
    (hmem_valid : ∀ j : Fin m, ∀ r₂ ∈ fiberReps j, P (rep j) r₂ = true)
    (hsurj : ∀ p : { p : (Fin 3 → Option (Fin 3)) × (Fin 3 → Option (Fin 3)) // P p.1 p.2 = true },
      ∃ (j : Fin m) (k : Fin (fiberReps j).length) (σ : Equiv.Perm (Fin 3)),
        conjRow σ p.1.1 = rep j ∧ conjRow σ p.1.2 = (fiberReps j)[k])
    (hinj : ∀ (j : Fin m) (k₁ k₂ : Fin (fiberReps j).length) (σ : Equiv.Perm (Fin 3)),
      conjRow σ (rep j) = rep j → conjRow σ (fiberReps j)[k₁] = (fiberReps j)[k₂] → k₁ = k₂) :
    Quotient (isoSetoid M (Fin 3)) ≃ Σ j : Fin m, Fin (fiberReps j).length :=
  (pairQuotientEquiv g₁ g₂ tableOfPair P htab_eval htab_valid htab_reconstruct hconj).trans
    (fiberClassifyEquiv rep P hdisj fiberReps hmem_valid hsurj hinj)

/-- Direct classification bijection `Quotient (isoSetoid M (Fin n)) ≃ Fin reps.length`
for `n = 1, 2` given an explicit irredundant list `reps` of pair representatives. -/
noncomputable def pairSmallClassifyEquiv {M : Type*} [Monoid M] (g₁ g₂ : M) {n : ℕ}
    (tableOfPair : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) →
      M → Fin n → Option (Fin n))
    (P : (Fin n → Option (Fin n)) → (Fin n → Option (Fin n)) → Bool)
    (htab_eval : ∀ p, tableOfPair p g₁ = p.1 ∧ tableOfPair p g₂ = p.2)
    (htab_valid : ∀ p, IsActionTable M n (tableOfPair p) ↔ P p.1 p.2 = true)
    (htab_reconstruct : ∀ α : PartialMonoidAction M (Fin n),
      tableOfPair (toActionTable α g₁, toActionTable α g₂) = toActionTable α)
    (hconj : ∀ σ p, conjTable σ (tableOfPair p) = tableOfPair (conjRow σ p.1, conjRow σ p.2))
    (reps : List ((Fin n → Option (Fin n)) × (Fin n → Option (Fin n))))
    (hmem_valid : ∀ q ∈ reps, P q.1 q.2 = true)
    (hsurj : ∀ p : { p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) // P p.1 p.2 = true },
      ∃ (k : Fin reps.length) (σ : Equiv.Perm (Fin n)),
        conjRow σ p.1.1 = reps[k].1 ∧ conjRow σ p.1.2 = reps[k].2)
    (hinj : ∀ (k₁ k₂ : Fin reps.length) (σ : Equiv.Perm (Fin n)),
      conjRow σ reps[k₁].1 = reps[k₂].1 → conjRow σ reps[k₁].2 = reps[k₂].2 → k₁ = k₂) :
    Quotient (isoSetoid M (Fin n)) ≃ Fin reps.length := by
  classical
  refine (pairQuotientEquiv g₁ g₂ tableOfPair P htab_eval htab_valid htab_reconstruct hconj).trans
    ⟨Quotient.lift (fun p ↦ (hsurj p).choose) ?_,
     fun k ↦ Quotient.mk _ ⟨reps[k], hmem_valid _ (List.get_mem _ _)⟩, ?_, ?_⟩
  · rintro a b ⟨σ, h1, h2⟩
    obtain ⟨σa, ha1, ha2⟩ := (hsurj a).choose_spec
    obtain ⟨σb, hb1, hb2⟩ := (hsurj b).choose_spec
    refine hinj _ _ (σb * σ * σa⁻¹) ?_ ?_
    · rw [conjRow_mul, conjRow_mul, ((conjRow_eq_iff σa _ _).mp ha1).symm, h1, hb1]
    · rw [conjRow_mul, conjRow_mul, ((conjRow_eq_iff σa _ _).mp ha2).symm, h2, hb2]
  · intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    apply Quotient.sound
    obtain ⟨σ, h1, h2⟩ := (hsurj p).choose_spec
    exact ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h1).symm, ((conjRow_eq_iff σ _ _).mp h2).symm⟩
  · intro k
    let p : { p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) // P p.1 p.2 = true } :=
      ⟨reps[k], hmem_valid _ (List.get_mem _ _)⟩
    obtain ⟨σ, h1, h2⟩ := (hsurj p).choose_spec
    exact (hinj k (hsurj p).choose σ h1 h2).symm

end PairActionModel

end Papers.arxiv_2607_22946
