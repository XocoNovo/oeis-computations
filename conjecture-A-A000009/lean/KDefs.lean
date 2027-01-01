import Data

namespace A9

def bT : Nat := pb * pT

def P1 : Nat := treeSum pb pk (expsPos pT pK)

def N1 : Nat := treeSum pb pk (expsNeg pT pK)

def P2 : Nat := treeSum (2 * pb) pk (expsPos ((pT + 1) / 2) pK)

def N2 : Nat := treeSum (2 * pb) pk (expsNeg ((pT + 1) / 2) pK)

def E1 : Nat := withVal (mk bT) fun m ↦ withVal P1 fun a ↦ withVal N1 fun c ↦ (a + (m + 1 - c)) &&& m

def E2 : Nat := withVal (mk bT) fun m ↦ withVal P2 fun a ↦ withVal N2 fun c ↦ (a + (m + 1 - c)) &&& m

def precs : List Nat := (List.range pk).map fun i ↦ min (pb * 2 ^ (i + 1)) bT

def Qp : Nat := withVal E1 fun e ↦ withVal (newtonS e precs 1) fun y ↦
  withVal E2 fun e2 ↦ (y * e2) &&& mk bT

def digS (x n : Nat) : Nat := (x >>> (pb * n)) % 2 ^ pb

def chkId (x : Nat) : Bool :=
  withVal P1 fun a ↦ withVal N1 fun c ↦ withVal P2 fun a2 ↦ withVal N2 fun c2 ↦
    withVal (mk bT) fun m ↦ ((x * a + c2) &&& m) == ((x * c + a2) &&& m)

def chkMask (x : Nat) : Bool := (x &&& maskDS pb ph pk) == 0

def chkVals (x : Nat) : Bool := getDigs pb pk x (baseIdx ++ tsIdx) == baseVals ++ tsVals

def chkSmall (x : Nat) : Bool := withVal (x &&& mk (pb * 48)) fun y ↦
  (List.range 147).all fun i ↦
    ((smallIdx.getD i []).map (digS y)).sum == i + 1 && ndOK ((smallIdx.getD i []).map (digS y))

def chkAll (x : Nat) : Bool := chkId x && chkMask x && chkVals x && chkSmall x

noncomputable def allND (x : Nat) (l : List Nat) : Bool :=
  List.rec true (fun y _ acc ↦ (Nat.ble 1 (x % y) && Nat.ble 1 (y % x)) && acc) l

noncomputable def ndOK2 (l : List Nat) : Bool :=
  List.rec true (fun x xs acc ↦ allND x xs && acc) l

noncomputable def ndGo : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | c + 1, x :: xs => allND x xs && ndGo c xs

noncomputable def ndBlock (a c : Nat) : Bool := ndGo c (CVL.drop a)

end A9
