module

public import Arratia.StripesProof
public import Arratia.BandTests

@[expose] public section

namespace Arratia.Stripes.Band

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem segment : Segment width 6291457 8388609 c192 c256 :=
  (combine
    (combine
    (combine
    (combine
    (checked (r:=6422529) (d:=c196) tested192 rfl rfl)
    (checked (r:=6553601) (d:=c200) tested196 rfl rfl))
    (combine
    (checked (r:=6684673) (d:=c204) tested200 rfl rfl)
    (checked (r:=6815745) (d:=c208) tested204 rfl rfl)))
    (combine
    (combine
    (checked (r:=6946817) (d:=c212) tested208 rfl rfl)
    (checked (r:=7077889) (d:=c216) tested212 rfl rfl))
    (combine
    (checked (r:=7208961) (d:=c220) tested216 rfl rfl)
    (checked (r:=7340033) (d:=c224) tested220 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=7471105) (d:=c228) tested224 rfl rfl)
    (checked (r:=7602177) (d:=c232) tested228 rfl rfl))
    (combine
    (checked (r:=7733249) (d:=c236) tested232 rfl rfl)
    (checked (r:=7864321) (d:=c240) tested236 rfl rfl)))
    (combine
    (combine
    (checked (r:=7995393) (d:=c244) tested240 rfl rfl)
    (checked (r:=8126465) (d:=c248) tested244 rfl rfl))
    (combine
    (checked (r:=8257537) (d:=c252) tested248 rfl rfl)
    (checked (r:=8388609) (d:=c256) tested252 rfl rfl)))))

end Arratia.Stripes.Band
