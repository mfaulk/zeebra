# linbox-driver (#2003). Not built by cargo or by CI: LinBox is not a dependency of Zeebra.
#
#   make -C tools/external/linbox-driver PREFIX=<prefix holding LinBox> OUT=<dir outside the checkout>
#   make -C tools/external/linbox-driver PREFIX=... OUT=... smoke
#
# PREFIX is the install prefix of LinBox, Givaro and FFLAS-FFPACK (their pkg-config files are read
# from $(PREFIX)/lib/pkgconfig). CXX and OPT are recorded in the binary and printed by
# `linbox-driver --version`, so a record names the flags it was built with.

PREFIX ?= $(HOME)/.local/opt/linbox
OUT ?= .
CXX ?= c++
OPT ?= -O3 -DNDEBUG

PKG := PKG_CONFIG_PATH=$(PREFIX)/lib/pkgconfig pkg-config
CXXFLAGS := -std=c++17 $(OPT) $(shell $(PKG) --cflags linbox)
LDLIBS := $(shell $(PKG) --libs linbox) -Wl,-rpath,$(PREFIX)/lib

$(OUT)/linbox-driver: linbox_driver.cpp Makefile
	@mkdir -p $(OUT)
	$(CXX) $(CXXFLAGS) -DDRIVER_CXX='"$(CXX)"' -DDRIVER_CXXFLAGS='"$(CXXFLAGS)"' $< $(LDLIBS) -o $@

.PHONY: smoke versions
smoke: $(OUT)/linbox-driver
	python3 smoke.py --driver $(OUT)/linbox-driver

versions:
	@$(PKG) --modversion linbox givaro fflas-ffpack
