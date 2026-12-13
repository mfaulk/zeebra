"""Forecast from completed batches only. No calibration by fixture or family."""


def forecasts(run):
    previous = current = None
    for k, cut in enumerate(run["cuts"], 1):
        degree = cut["degree"]
        if current is None or degree < current["degree"]:
            previous = None
            current = cut
        elif degree > current["degree"]:
            previous, current = current, cut
        else:
            current = {key: max(value, current[key]) for key, value in cut.items()}
        if not previous or not cut["pending"]:
            continue
        gap = degree - previous["degree"]

        def growth(key):
            return (current[key] / previous[key]) ** (1 / gap) if previous[key] else 0

        live = current["live"] / run["budget"]
        scores = dict(bytes=live * growth("live"), entries=live * growth("entries"))
        if run["arm"] == "f4":
            scores["columns"] = current["columns"] * growth("columns") / run["columns"]
        yield k, cut["ns"], scores
