module

public import Arratia.StripesProof
public import Arratia.BroadTests

@[expose] public section

namespace Arratia.Stripes.Broad

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem segment : Segment width 1 6291457 c0 c192 :=
  (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=131073) (d:=c4) tested0 rfl rfl)
    (combine
    (checked (r:=262145) (d:=c8) tested4 rfl rfl)
    (checked (r:=393217) (d:=c12) tested8 rfl rfl)))
    (combine
    (checked (r:=524289) (d:=c16) tested12 rfl rfl)
    (combine
    (checked (r:=655361) (d:=c20) tested16 rfl rfl)
    (checked (r:=786433) (d:=c24) tested20 rfl rfl))))
    (combine
    (combine
    (checked (r:=917505) (d:=c28) tested24 rfl rfl)
    (combine
    (checked (r:=1048577) (d:=c32) tested28 rfl rfl)
    (checked (r:=1179649) (d:=c36) tested32 rfl rfl)))
    (combine
    (checked (r:=1310721) (d:=c40) tested36 rfl rfl)
    (combine
    (checked (r:=1441793) (d:=c44) tested40 rfl rfl)
    (checked (r:=1572865) (d:=c48) tested44 rfl rfl)))))
    (combine
    (combine
    (combine
    (checked (r:=1703937) (d:=c52) tested48 rfl rfl)
    (combine
    (checked (r:=1835009) (d:=c56) tested52 rfl rfl)
    (checked (r:=1966081) (d:=c60) tested56 rfl rfl)))
    (combine
    (checked (r:=2097153) (d:=c64) tested60 rfl rfl)
    (combine
    (checked (r:=2228225) (d:=c68) tested64 rfl rfl)
    (checked (r:=2359297) (d:=c72) tested68 rfl rfl))))
    (combine
    (combine
    (checked (r:=2490369) (d:=c76) tested72 rfl rfl)
    (combine
    (checked (r:=2621441) (d:=c80) tested76 rfl rfl)
    (checked (r:=2752513) (d:=c84) tested80 rfl rfl)))
    (combine
    (checked (r:=2883585) (d:=c88) tested84 rfl rfl)
    (combine
    (checked (r:=3014657) (d:=c92) tested88 rfl rfl)
    (checked (r:=3145729) (d:=c96) tested92 rfl rfl))))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=3276801) (d:=c100) tested96 rfl rfl)
    (combine
    (checked (r:=3407873) (d:=c104) tested100 rfl rfl)
    (checked (r:=3538945) (d:=c108) tested104 rfl rfl)))
    (combine
    (checked (r:=3670017) (d:=c112) tested108 rfl rfl)
    (combine
    (checked (r:=3801089) (d:=c116) tested112 rfl rfl)
    (checked (r:=3932161) (d:=c120) tested116 rfl rfl))))
    (combine
    (combine
    (checked (r:=4063233) (d:=c124) tested120 rfl rfl)
    (combine
    (checked (r:=4194305) (d:=c128) tested124 rfl rfl)
    (checked (r:=4325377) (d:=c132) tested128 rfl rfl)))
    (combine
    (checked (r:=4456449) (d:=c136) tested132 rfl rfl)
    (combine
    (checked (r:=4587521) (d:=c140) tested136 rfl rfl)
    (checked (r:=4718593) (d:=c144) tested140 rfl rfl)))))
    (combine
    (combine
    (combine
    (checked (r:=4849665) (d:=c148) tested144 rfl rfl)
    (combine
    (checked (r:=4980737) (d:=c152) tested148 rfl rfl)
    (checked (r:=5111809) (d:=c156) tested152 rfl rfl)))
    (combine
    (checked (r:=5242881) (d:=c160) tested156 rfl rfl)
    (combine
    (checked (r:=5373953) (d:=c164) tested160 rfl rfl)
    (checked (r:=5505025) (d:=c168) tested164 rfl rfl))))
    (combine
    (combine
    (checked (r:=5636097) (d:=c172) tested168 rfl rfl)
    (combine
    (checked (r:=5767169) (d:=c176) tested172 rfl rfl)
    (checked (r:=5898241) (d:=c180) tested176 rfl rfl)))
    (combine
    (checked (r:=6029313) (d:=c184) tested180 rfl rfl)
    (combine
    (checked (r:=6160385) (d:=c188) tested184 rfl rfl)
    (checked (r:=6291457) (d:=c192) tested188 rfl rfl)))))))

end Arratia.Stripes.Broad
