import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80700

open PEqualNP.CircuitLowerBounds

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def shapeB (C : Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : Circuit} (h : shapeB C = true) : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  cases hg' : g.op <;> rw [hg'] at h2 <;> simp_all [okOp]

def wit : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.or, [8, 20]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 22]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.and, [12, 23]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.and, [2, 21]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [29, 26]⟩, ⟨GateOp.or, [30, 27]⟩, ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80700

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_80700 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4478826106 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_80700.wit, PEqualNP.Outside.L_meta_80700.shapeB_sound (by decide +kernel), by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel, by decide, by decide +kernel⟩
