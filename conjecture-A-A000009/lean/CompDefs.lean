namespace A9

def gp (j : Nat) : Nat := j * (3 * j - 1) / 2

def gm (j : Nat) : Nat := j * (3 * j + 1) / 2

def contrib (c U j : Nat) : Nat :=
  (if gp (j + 1) < U then c ^ gp (j + 1) else 0) + (if gm (j + 1) < U then c ^ gm (j + 1) else 0)

def penPos (c U K : Nat) : Nat :=
  1 + ((List.range K).map fun j ↦ if (j + 1) % 2 = 0 then contrib c U j else 0).sum

def penNeg (c U K : Nat) : Nat :=
  ((List.range K).map fun j ↦ if (j + 1) % 2 = 1 then contrib c U j else 0).sum

def dig (B x n : Nat) : Nat := x / B ^ n % B

def maskD (b h : Nat) : Nat → Nat
  | 0 => (2 ^ (b - h) - 1) <<< h
  | k + 1 => maskD b h k ||| (maskD b h k <<< (2 ^ k * b))

def sb : List Nat → Nat
  | [] => 1
  | v :: L => sb L ||| (sb L <<< v)

def grow (a : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | t :: ts, H => decide (t + a ≤ H + 1) && grow a ts (H + t)

def ndOK : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ y % x != 0 && x % y != 0) && ndOK xs

def withVal {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

def mk (n : Nat) : Nat := (1 <<< n) - 1

def treeSum (b : Nat) : Nat → List Nat → Nat
  | 0, es => es.length
  | d + 1, es =>
    match es with
    | [] => 0
    | _ :: _ =>
      treeSum b d (es.filter (fun e ↦ e < 2 ^ d)) +
        (treeSum b d ((es.filter (fun e ↦ ¬ e < 2 ^ d)).map (· - 2 ^ d)) <<< (b * 2 ^ d))

def getDigs (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, x, ms => ms.map fun _ ↦ x % 2 ^ b
  | d + 1, x, ms =>
    match ms with
    | [] => []
    | _ :: _ =>
      withVal x fun x ↦
        getDigs b d (x &&& mk (b * 2 ^ d)) (ms.filter (fun m ↦ m < 2 ^ d)) ++
          getDigs b d (x >>> (b * 2 ^ d)) ((ms.filter (fun m ↦ ¬ m < 2 ^ d)).map (· - 2 ^ d))

def expsPos (U K : Nat) : List Nat :=
  0 :: (List.range K).flatMap fun j ↦ if (j + 1) % 2 = 0 then
    (if gp (j + 1) < U then [gp (j + 1)] else []) ++ (if gm (j + 1) < U then [gm (j + 1)] else [])
    else []

def expsNeg (U K : Nat) : List Nat :=
  (List.range K).flatMap fun j ↦ if (j + 1) % 2 = 1 then
    (if gp (j + 1) < U then [gp (j + 1)] else []) ++ (if gm (j + 1) < U then [gm (j + 1)] else [])
    else []

def nstep (E n y : Nat) : Nat :=
  withVal y fun y ↦ withVal (mk n) fun m ↦ withVal ((E &&& m) * y &&& m) fun t ↦
    withVal ((2 + (m + 1) - t) &&& m) fun u ↦ (y * u) &&& m

def newtonS (E : Nat) : List Nat → Nat → Nat
  | [], y => y
  | n :: ns, y => newtonS E ns (nstep E n y)

def maskDS (b h : Nat) : Nat → Nat
  | 0 => (2 ^ (b - h) - 1) <<< h
  | k + 1 => withVal (maskDS b h k) fun m ↦ m ||| (m <<< (2 ^ k * b))

end A9
