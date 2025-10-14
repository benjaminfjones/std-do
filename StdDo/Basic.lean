-- To give `Main.lean` something to lean on
def hello := "world"

/-!
# Additional stdlib lemmas used in the main verification
-/

namespace List

theorem exists_mem_iff_exists_getElem {α : Type} (P : α → Prop) (l : List α) :
    (∃ x ∈ l, P x) ↔ ∃ (i : Nat), ∃ hi, P (l[i]'hi) := by
  constructor
  case mp =>
    rintro ⟨x, hxmem, hxp⟩
    rcases (mem_iff_getElem.mp hxmem) with ⟨i, hi, hlia⟩
    rw [← hlia] at hxp
    exact ⟨i, hi, hxp⟩
  case mpr =>
    rintro ⟨ i, hi, hp ⟩
    let x := l[i]'hi
    have hxl : x ∈ l := (mem_iff_getElem.mpr ⟨i, hi, by rfl⟩ )
    exact ⟨x, ⟨hxl, hp⟩⟩

  /-
  An ExistsPair R l term means that there is a pair of indices i, j with i < j
  and `R i j`. It reuses `List.pairwise` which has useful @[simp] and @[grind] lemmas.

  not_pairwise : ¬ ∀ i, j, (i < j → ¬ R l[i] l[j])
               : ¬ ∀ i, j, (¬ i < j ∨ ¬ R l[i] l[j])
                 ∃ i, j, i < j ∧ R l[i] l[j]

  The structure has a single field of type Prop so it can be used directly as a Prop
  (see next theorem).
  -/
  structure ExistsPair (R : α → α → Prop) (l : List α) where
    not_pairwise : ¬ l.Pairwise (fun p q => ¬ R p q)

  -- ExistsPair definition as iff
  theorem existsPair_iff_not_pairwise {P : α → α → Prop} {l : List α} :
      ExistsPair P l ↔ ¬ Pairwise (fun p q => ¬ P p q) l := by
    grind [ExistsPair]

  -- Lemmas about ExistsPair and list structure are simple consequences of the
  -- definition.
  @[simp, grind]
  theorem not_existsPair_nil {P : α → α → Prop} : ¬ ExistsPair P [] := by
    simp only [existsPair_iff_not_pairwise, Pairwise.nil, not_true_eq_false, not_false_eq_true]

  @[simp, grind]
  theorem existsPair_cons {P : α → α → Prop} {x : α} {xs : List α} :
      ExistsPair P (x::xs) ↔ (∃ y ∈ xs, P x y) ∨ ExistsPair P xs := by
    grind [existsPair_iff_not_pairwise]

  @[simp, grind]
  theorem existsPair_append {P : α → α → Prop} {xs ys : List α} :
      ExistsPair P (xs ++ ys) ↔ ExistsPair P xs ∨ ExistsPair P ys ∨ (∃ x ∈ xs, ∃ y ∈ ys, P x y) := by
    grind [existsPair_iff_not_pairwise]

end List
