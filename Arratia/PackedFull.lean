module

public import Arratia.PackedBatch1
public import Arratia.PackedBatch2
public import Arratia.PackedBatch3

@[expose] public section

namespace Arratia.Packed

theorem complete : block 100000000 422 43 = true :=
  (append (a:=168) (b:=254) (append (a:=58) (b:=110) (append (a:=18) (b:=40) block43 (append (a:=18) (b:=22) block61 block79)) (append (a:=50) (b:=60) (append (a:=26) (b:=24) block101 block127) (append (a:=30) (b:=30) block151 block181))) (append (a:=126) (b:=128) (append (a:=66) (b:=60) (append (a:=30) (b:=36) block211 block241) (append (a:=30) (b:=30) block277 block307)) (append (a:=64) (b:=64) (append (a:=30) (b:=34) block337 block367) (append (a:=32) (b:=32) block401 block433))))

end Arratia.Packed
